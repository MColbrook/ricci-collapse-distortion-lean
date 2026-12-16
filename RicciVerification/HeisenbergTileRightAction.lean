module

public import RicciVerification.HeisenbergTileLift
public import RicciVerification.HeisenbergDilationAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual right multiplication of scaled tile indices, with exact remainder.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream ordered unit tiles, realification, dilation and
discrete-to-continuum planning and is excluded from independent complete-
body reviews of this implementation. The author ran no Lean, SSH, native
checks, logs or Comparator.

At positive real r, delta_r x has the actual unique factorization
realify(p)*c with c in the half-open unit remainder box. The action replaces
p by p*a and retains that same c, then applies delta_(r inverse). It is an
actual algebraic equivalence, with inverse parameter a inverse. The order
is T_b(T_a(x))=T_(a*b)(x); no left/right commutation is used.

The actual coordinate right translation by delta_(r inverse)(realify a)
has exactly the same horizontal coordinates. With the source's
nonsymmetric central term, the signed discrepancy TILE minus RIGHT is
sum_i (a.x_i*c.y_i-c.x_i*a.y_i)/r^2. The half-open remainder bounds imply
the explicit absolute bound sum_i (abs a.x_i+abs a.y_i)/r^2.
All ranks including zero, all signed lattice a, all x and positive r are
included. Intermediate reconstruction formulas valid for all real r
use total real inverse and make no cancellation claim at r=0.

Only algebraic/action and central-error statements are asserted here.
No continuity, measurability or measure preservation of this piecewise
tile action is assumed or concluded. A measure-preservation proof still
requires actual countable measurable tile-piece transport. No CC metric
identification, flow convergence, phase classification or NY endpoint is
asserted. Actual factorization/uniqueness, realification and dilation
retain their separately credited owned-source provenance. Canonical
group/equivalence algebra, finite sums, norm triangles and ring proofs
retain the pinned Lean/Mathlib authors' original Apache2 attribution,
including Mario Carneiro, Kevin Kappelmann, Jeremy Avigad and the original
contributors through the owned imports. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open scoped BigOperators

namespace RicciVerification.HeisenbergTileRightAction
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergDilationAlgebra HeisenbergUnitTiles HeisenbergTileLift

def scaledPoint {m : ℕ} (r : ℝ) (x : CoordinateSpace m) : HeisenbergPoint m :=
  (pointEquiv m).symm (coordinateDilation r x)

def scaledTileIndex {m : ℕ} (r : ℝ) (x : CoordinateSpace m) : Lattice.Point m :=
  latticeTileIndex (scaledPoint r x)

def scaledTileRemainder {m : ℕ} (r : ℝ) (x : CoordinateSpace m) : HeisenbergPoint m :=
  realRemainder (scaledPoint r x)

theorem scaledTileRemainder_isUnit {m : ℕ} (r : ℝ) (x : CoordinateSpace m) :
    IsUnitTileRemainder (scaledTileRemainder r x) :=
  realRemainder_isUnit (scaledPoint r x)

def tileReconstruct {m : ℕ} (r : ℝ) (p : Lattice.Point m) (c : HeisenbergPoint m) :
    CoordinateSpace m :=
  coordinateDilation r⁻¹ (pointEquiv m (heisenbergMul (Lattice.realify p) c))

theorem scaledPoint_tileReconstruct {m : ℕ} {r : ℝ} (hr : 0<r)
    (p : Lattice.Point m) (c : HeisenbergPoint m) :
    scaledPoint r (tileReconstruct r p c)=heisenbergMul (Lattice.realify p) c := by
  apply (pointEquiv m).injective
  simp only [scaledPoint,tileReconstruct,Equiv.apply_symm_apply]
  simpa only [inv_inv] using
    coordinateDilation_inv_left (s:=r⁻¹) (inv_ne_zero hr.ne')
      (pointEquiv m (heisenbergMul (Lattice.realify p) c))

theorem tileReconstruct_index_remainder {m : ℕ} {r : ℝ} (hr : 0<r)
    (p : Lattice.Point m) (c : HeisenbergPoint m) (hc : IsUnitTileRemainder c) :
    scaledTileIndex r (tileReconstruct r p c)=p ∧
      scaledTileRemainder r (tileReconstruct r p c)=c := by
  change latticeTileIndex (scaledPoint r (tileReconstruct r p c))=p ∧
    realRemainder (scaledPoint r (tileReconstruct r p c))=c
  rw [scaledPoint_tileReconstruct hr]
  exact unit_tile_left_unique (heisenbergMul (Lattice.realify p) c) p c hc rfl

theorem tileReconstruct_factorization {m : ℕ} {r : ℝ} (hr : 0<r)
    (x : CoordinateSpace m) :
    tileReconstruct r (scaledTileIndex r x) (scaledTileRemainder r x)=x := by
  unfold tileReconstruct scaledTileIndex scaledTileRemainder
  rw [unit_tile_left_factorization]
  simpa only [scaledPoint,Equiv.apply_symm_apply] using
    coordinateDilation_inv_left hr.ne' x

def tileRightAction {m : ℕ} (r : ℝ) (a : Lattice.Point m)
    (x : CoordinateSpace m) : CoordinateSpace m :=
  tileReconstruct r (scaledTileIndex r x*a) (scaledTileRemainder r x)

theorem tileRightAction_index {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (x : CoordinateSpace m) :
    scaledTileIndex r (tileRightAction r a x)=scaledTileIndex r x*a :=
  (tileReconstruct_index_remainder hr (scaledTileIndex r x*a)
    (scaledTileRemainder r x) (scaledTileRemainder_isUnit r x)).1

theorem tileRightAction_remainder {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (x : CoordinateSpace m) :
    scaledTileRemainder r (tileRightAction r a x)=scaledTileRemainder r x :=
  (tileReconstruct_index_remainder hr (scaledTileIndex r x*a)
    (scaledTileRemainder r x) (scaledTileRemainder_isUnit r x)).2

theorem tileRightAction_one {m : ℕ} {r : ℝ} (hr : 0<r)
    (x : CoordinateSpace m) :
    tileRightAction r (1 : Lattice.Point m) x=x := by
  unfold tileRightAction
  rw [mul_one]
  exact tileReconstruct_factorization hr x

/-- Apply a first and b second: the actual right index becomes p*(a*b). -/
theorem tileRightAction_comp {m : ℕ} {r : ℝ} (hr : 0<r)
    (a b : Lattice.Point m) (x : CoordinateSpace m) :
    tileRightAction r b (tileRightAction r a x)=tileRightAction r (a*b) x := by
  change tileReconstruct r (scaledTileIndex r (tileRightAction r a x)*b)
      (scaledTileRemainder r (tileRightAction r a x))=
    tileReconstruct r (scaledTileIndex r x*(a*b)) (scaledTileRemainder r x)
  rw [tileRightAction_index hr,tileRightAction_remainder hr,mul_assoc]

theorem tileRightAction_inv_left {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (x : CoordinateSpace m) :
    tileRightAction r a⁻¹ (tileRightAction r a x)=x := by
  rw [tileRightAction_comp hr,mul_inv_cancel,tileRightAction_one hr]

theorem tileRightAction_inv_right {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (x : CoordinateSpace m) :
    tileRightAction r a (tileRightAction r a⁻¹ x)=x := by
  rw [tileRightAction_comp hr,inv_mul_cancel,tileRightAction_one hr]

/-- Algebraic equivalence only; no measurability or continuity is installed. -/
def tileRightEquiv {m : ℕ} {r : ℝ} (hr : 0<r) (a : Lattice.Point m) :
    CoordinateSpace m≃CoordinateSpace m where
  toFun := tileRightAction r a
  invFun := tileRightAction r a⁻¹
  left_inv := tileRightAction_inv_left hr a
  right_inv := tileRightAction_inv_right hr a

theorem coordinateMul_swap_central {m : ℕ} (p a c : CoordinateSpace m) :
    (coordinateMul (coordinateMul p a) c).2-
      (coordinateMul (coordinateMul p c) a).2=
        ∑j : Fin m,(a.1.1 j*c.1.2 j-c.1.1 j*a.1.2 j) := by
  unfold coordinateMul
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem tileReconstruct_mul_formula {m : ℕ} (r : ℝ)
    (p a : Lattice.Point m) (c : HeisenbergPoint m) :
    tileReconstruct r (p*a) c=
      coordinateDilation r⁻¹
        (coordinateMul
          (coordinateMul (pointEquiv m (Lattice.realify p)) (pointEquiv m (Lattice.realify a)))
          (pointEquiv m c)) := by
  simp only [tileReconstruct,Lattice.realify_mul,pointEquiv_mul]

theorem coordinateRightTranslation_tileReconstruct {m : ℕ} (r : ℝ)
    (p a : Lattice.Point m) (c : HeisenbergPoint m) :
    coordinateRightTranslation (coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify a)))
      (tileReconstruct r p c)=
        coordinateDilation r⁻¹
          (coordinateMul
            (coordinateMul (pointEquiv m (Lattice.realify p)) (pointEquiv m c))
            (pointEquiv m (Lattice.realify a))) := by
  simp only [tileReconstruct,coordinateRightTranslation,pointEquiv_mul,coordinateDilation_mul]

theorem tileReconstruct_right_horizontal {m : ℕ} (r : ℝ)
    (p a : Lattice.Point m) (c : HeisenbergPoint m) :
    (tileReconstruct r (p*a) c).1=
      (coordinateRightTranslation (coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify a)))
        (tileReconstruct r p c)).1 := by
  rw [tileReconstruct_mul_formula,coordinateRightTranslation_tileReconstruct]
  apply Prod.ext
  · funext j
    change r⁻¹*((p.x j : ℝ)+(a.x j : ℝ)+c.x j)=
      r⁻¹*((p.x j : ℝ)+c.x j+(a.x j : ℝ))
    ring
  · funext j
    change r⁻¹*((p.y j : ℝ)+(a.y j : ℝ)+c.y j)=
      r⁻¹*((p.y j : ℝ)+c.y j+(a.y j : ℝ))
    ring

/-- Signed discrepancy is TILE minus the actual RIGHT translated point. -/
theorem tileReconstruct_central_error {m : ℕ} (r : ℝ)
    (p a : Lattice.Point m) (c : HeisenbergPoint m) :
    (tileReconstruct r (p*a) c).2-
      (coordinateRightTranslation (coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify a)))
        (tileReconstruct r p c)).2=
      (∑j : Fin m,((a.x j : ℝ)*c.y j-c.x j*(a.y j : ℝ)))/r^2 := by
  have h := coordinateMul_swap_central (pointEquiv m (Lattice.realify p))
    (pointEquiv m (Lattice.realify a)) (pointEquiv m c)
  rw [tileReconstruct_mul_formula,coordinateRightTranslation_tileReconstruct]
  change (r⁻¹)^2*
      (coordinateMul
        (coordinateMul (pointEquiv m (Lattice.realify p)) (pointEquiv m (Lattice.realify a)))
        (pointEquiv m c)).2-
    (r⁻¹)^2*
      (coordinateMul
        (coordinateMul (pointEquiv m (Lattice.realify p)) (pointEquiv m c))
        (pointEquiv m (Lattice.realify a))).2=_
  rw [←mul_sub,h]
  change (r⁻¹)^2*(∑j : Fin m,((a.x j : ℝ)*c.y j-c.x j*(a.y j : ℝ)))=
    (∑j : Fin m,((a.x j : ℝ)*c.y j-c.x j*(a.y j : ℝ)))/r^2
  simp only [div_eq_mul_inv,inv_pow]
  ring

theorem unitRemainder_commutator_bound {m : ℕ}
    (a : Lattice.Point m) (c : HeisenbergPoint m) (hc : IsUnitTileRemainder c) :
    |∑j : Fin m,((a.x j : ℝ)*c.y j-c.x j*(a.y j : ℝ))|≤
      ∑j : Fin m,(|(a.x j : ℝ)|+|(a.y j : ℝ)|) := by
  have hterm (j : Fin m) :
      |(a.x j : ℝ)*c.y j-c.x j*(a.y j : ℝ)|≤|(a.x j : ℝ)|+|(a.y j : ℝ)| := by
    have hx : |c.x j|≤1 := by
      rw [abs_of_nonneg (hc.1 j).1]
      exact (hc.1 j).2.le
    have hy : |c.y j|≤1 := by
      rw [abs_of_nonneg (hc.2.1 j).1]
      exact (hc.2.1 j).2.le
    calc
      _≤|(a.x j : ℝ)*c.y j|+|c.x j*(a.y j : ℝ)| := by
        simpa only [Real.norm_eq_abs] using
          norm_sub_le ((a.x j : ℝ)*c.y j) (c.x j*(a.y j : ℝ))
      _=|(a.x j : ℝ)| * |c.y j|+|c.x j| * |(a.y j : ℝ)| := by rw [abs_mul,abs_mul]
      _≤|(a.x j : ℝ)| * 1+1 * |(a.y j : ℝ)| :=
        add_le_add
          (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
      _=_ := by ring
  calc
    _≤∑j : Fin m,|(a.x j : ℝ)*c.y j-c.x j*(a.y j : ℝ)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (Finset.univ : Finset (Fin m))
          (fun j => (a.x j : ℝ)*c.y j-c.x j*(a.y j : ℝ)))
    _≤_ := Finset.sum_le_sum (fun j _ => hterm j)

theorem tileReconstruct_central_error_le {m : ℕ} (r : ℝ)
    (p a : Lattice.Point m) (c : HeisenbergPoint m) (hc : IsUnitTileRemainder c) :
    |(tileReconstruct r (p*a) c).2-
      (coordinateRightTranslation (coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify a)))
        (tileReconstruct r p c)).2|≤
      (∑j : Fin m,(|(a.x j : ℝ)|+|(a.y j : ℝ)|))/r^2 := by
  rw [tileReconstruct_central_error,abs_div,abs_of_nonneg (sq_nonneg r)]
  exact div_le_div_of_nonneg_right (unitRemainder_commutator_bound a c hc) (sq_nonneg r)

theorem tileRightAction_horizontal {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (x : CoordinateSpace m) :
    (tileRightAction r a x).1=
      (coordinateRightTranslation (coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify a))) x).1 := by
  simpa only [tileRightAction,tileReconstruct_factorization hr x] using
    tileReconstruct_right_horizontal r (scaledTileIndex r x) a (scaledTileRemainder r x)

theorem tileRightAction_central_error {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (x : CoordinateSpace m) :
    (tileRightAction r a x).2-
      (coordinateRightTranslation (coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify a))) x).2=
      (∑j : Fin m,((a.x j : ℝ)*(scaledTileRemainder r x).y j-
        (scaledTileRemainder r x).x j*(a.y j : ℝ)))/r^2 := by
  simpa only [tileRightAction,tileReconstruct_factorization hr x] using
    tileReconstruct_central_error r (scaledTileIndex r x) a (scaledTileRemainder r x)

theorem tileRightAction_central_error_le {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (x : CoordinateSpace m) :
    |(tileRightAction r a x).2-
      (coordinateRightTranslation (coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify a))) x).2|≤
      (∑j : Fin m,(|(a.x j : ℝ)|+|(a.y j : ℝ)|))/r^2 := by
  simpa only [tileRightAction,tileReconstruct_factorization hr x] using
    tileReconstruct_central_error_le r (scaledTileIndex r x) a (scaledTileRemainder r x)
      (scaledTileRemainder_isUnit r x)

end
end RicciVerification.HeisenbergTileRightAction

#print axioms RicciVerification.HeisenbergTileRightAction.scaledPoint
#print axioms RicciVerification.HeisenbergTileRightAction.scaledTileIndex
#print axioms RicciVerification.HeisenbergTileRightAction.scaledTileRemainder
#print axioms RicciVerification.HeisenbergTileRightAction.scaledTileRemainder_isUnit
#print axioms RicciVerification.HeisenbergTileRightAction.tileReconstruct
#print axioms RicciVerification.HeisenbergTileRightAction.scaledPoint_tileReconstruct
#print axioms RicciVerification.HeisenbergTileRightAction.tileReconstruct_index_remainder
#print axioms RicciVerification.HeisenbergTileRightAction.tileReconstruct_factorization
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_index
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_remainder
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_one
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_comp
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_inv_left
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_inv_right
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightEquiv
#print axioms RicciVerification.HeisenbergTileRightAction.coordinateMul_swap_central
#print axioms RicciVerification.HeisenbergTileRightAction.tileReconstruct_mul_formula
#print axioms RicciVerification.HeisenbergTileRightAction.coordinateRightTranslation_tileReconstruct
#print axioms RicciVerification.HeisenbergTileRightAction.tileReconstruct_right_horizontal
#print axioms RicciVerification.HeisenbergTileRightAction.tileReconstruct_central_error
#print axioms RicciVerification.HeisenbergTileRightAction.unitRemainder_commutator_bound
#print axioms RicciVerification.HeisenbergTileRightAction.tileReconstruct_central_error_le
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_horizontal
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_central_error
#print axioms RicciVerification.HeisenbergTileRightAction.tileRightAction_central_error_le