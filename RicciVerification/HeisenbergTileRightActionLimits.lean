module

public import RicciVerification.HeisenbergTileRightActionMeasure
public import RicciVerification.HeisenbergCoordinateBoxContainment
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform ordinary-coordinate limits of the actual right tile-index actions.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream tile actions, coordinate translations, local L1
compactness and varying-map planning, and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean,
SSH, native checks, logs or Comparator.

The ordinary finite-Pi/product norm is used throughout. The tile action
and the actual right translation have identical horizontal coordinates;
their distance is therefore exactly the absolute central discrepancy.
The owned remainder estimate bounds that discrepancy uniformly in the
source point by sum(abs a.x+abs a.y)/r^2. This equals the horizontal size
of the ACTUAL normalized lattice parameter divided by r. Consequently
convergence of those parameters, together with natural r tending to
infinity, proves uniform decay of the error, including rank zero.

On the fixed box of radius H, right translation is Lipschitz in its
parameter with the explicit bound 1+m*H. This proves uniform-on-box
convergence of both the parameter translations and the actual tile
actions. A convergent scalar error sequence has bounded full range,
including every initial index; compactness bounds the fixed limiting
translation image. These yield one natural output box for ALL indices
and the limiting translation. No continuity of the tile action is
assumed. Its genuine measurability and volume preservation are reused
from the separately credited countable-tile transport proof.

All natural ranks and box radii, including zero, all signed lattice
parameters and all natural positive radii are included. No balanced-word
approximation to a horizontal exponential, varying-map L1 conclusion,
CC identification, phase propagation, classification or Naor--Young
endpoint is asserted. In particular this file does not import the
unexecuted varying-map L1 draft.

Canonical product/Pi norms retain Patrick Massot's, Johannes Holzl's and
Yael Dillies's Apache2 attribution. Convergent-sequence boundedness
retains Jeremy Avigad's, Robert Y. Lewis's, Johannes Holzl's, Mario
Carneiro's and Sebastien Gouezel's attribution. Specific limits retain
Sebastien Gouezel's, Johannes Holzl's, Yury Kudryashov's and Patrick
Massot's attribution. The other pinned Lean/Mathlib contributors and
the owned exact action/measure suppliers retain their original
attribution through the explicit imports. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace RicciVerification.HeisenbergTileRightActionLimits
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergCoordinateBoxes HeisenbergCoordinateBoxContainment
open HeisenbergTileRightAction HeisenbergTileRightActionMeasure

def normalizedLatticePoint {m : ℕ} (r : ℝ) (a : Lattice.Point m) :
    CoordinateSpace m :=
  coordinateDilation r⁻¹ (pointEquiv m (Lattice.realify a))

def horizontalSize {m : ℕ} (b : CoordinateSpace m) : ℝ :=
  ∑j : Fin m, (|b.1.1 j|+|b.1.2 j|)

theorem continuous_horizontalSize (m : ℕ) :
    Continuous (horizontalSize : CoordinateSpace m→ℝ) := by
  unfold horizontalSize
  fun_prop

def tileActionError {m : ℕ} (r : ℝ) (a : Lattice.Point m) : ℝ :=
  (∑j : Fin m, (|(a.x j : ℝ)|+|(a.y j : ℝ)|))/r^2

theorem tileActionError_nonneg {m : ℕ} (r : ℝ) (a : Lattice.Point m) :
    0≤tileActionError r a := by
  unfold tileActionError
  exact div_nonneg
    (Finset.sum_nonneg (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
    (sq_nonneg r)

theorem coordinateSpace_dist_of_horizontal_eq {m : ℕ}
    (x y : CoordinateSpace m) (hxy : x.1=y.1) :
    dist x y=|x.2-y.2| := by
  rw [dist_eq_norm,Prod.norm_def]
  have hh : (x-y).1=0 := by
    change x.1-y.1=0
    exact sub_eq_zero.mpr hxy
  rw [hh,norm_zero,max_eq_right (norm_nonneg _)]
  exact Real.norm_eq_abs (x.2-y.2)

theorem tileRightAction_dist_le {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (x : CoordinateSpace m) :
    dist (tileRightAction r a x)
      (coordinateRightTranslation (normalizedLatticePoint r a) x)≤tileActionError r a := by
  unfold normalizedLatticePoint
  rw [coordinateSpace_dist_of_horizontal_eq _ _ (tileRightAction_horizontal hr a x)]
  exact tileRightAction_central_error_le hr a x

theorem normalizedLatticePoint_horizontalSize {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) :
    horizontalSize (normalizedLatticePoint r a)=
      (∑j : Fin m, (|(a.x j : ℝ)|+|(a.y j : ℝ)|))/r := by
  change (∑j : Fin m, (|r⁻¹*(a.x j : ℝ)|+|r⁻¹*(a.y j : ℝ)|))=_
  simp_rw [abs_mul,abs_of_pos (inv_pos.mpr hr)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [div_eq_mul_inv]
  ring

theorem tileActionError_eq_horizontalSize {m : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) :
    tileActionError r a=horizontalSize (normalizedLatticePoint r a)/r := by
  rw [normalizedLatticePoint_horizontalSize hr]
  unfold tileActionError
  rw [div_div,pow_two]

theorem tendsto_tileActionError {m : ℕ}
    (r : ℕ→ℕ) (a : ℕ→Lattice.Point m) (b : CoordinateSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hb : Tendsto (fun j => normalizedLatticePoint (r j : ℝ) (a j)) atTop (𝓝 b)) :
    Tendsto (fun j => tileActionError (r j : ℝ) (a j)) atTop (𝓝 0) := by
  have hsize := ((continuous_horizontalSize m).tendsto b).comp hb
  have hinv : Tendsto (fun j => 1/(r j : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hrTop
  have he : (fun j => tileActionError (r j : ℝ) (a j))=
      (fun j => horizontalSize (normalizedLatticePoint (r j : ℝ) (a j))*(1/(r j : ℝ))) := by
    funext j
    have hrj : 0<(r j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
    rw [tileActionError_eq_horizontalSize hrj,div_eq_mul_inv,one_div]
  rw [he]
  simpa only [mul_zero,Function.comp_apply] using hsize.mul hinv

theorem coordinateRightTranslation_horizontal_sub {m : ℕ}
    (c d x : CoordinateSpace m) :
    (coordinateRightTranslation c x-coordinateRightTranslation d x).1=c.1-d.1 := by
  apply Prod.ext
  · funext j
    change (x.1.1 j+c.1.1 j)-(x.1.1 j+d.1.1 j)=c.1.1 j-d.1.1 j
    ring
  · funext j
    change (x.1.2 j+c.1.2 j)-(x.1.2 j+d.1.2 j)=c.1.2 j-d.1.2 j
    ring

theorem coordinateRightTranslation_central_sub {m : ℕ}
    (c d x : CoordinateSpace m) :
    (coordinateRightTranslation c x).2-(coordinateRightTranslation d x).2=
      c.2-d.2+∑j : Fin m, (x.1.1 j*(c.1.2 j-d.1.2 j)) := by
  change (x.2+c.2+∑j : Fin m, x.1.1 j*c.1.2 j)-
      (x.2+d.2+∑j : Fin m, x.1.1 j*d.1.2 j)=_
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

theorem coordinateRightTranslation_parameter_dist_le {m H : ℕ}
    (c d x : CoordinateSpace m) (hx : x∈coordinateBox m H) :
    dist (coordinateRightTranslation c x) (coordinateRightTranslation d x)≤
      (1+(m : ℝ)*(H : ℝ))*dist c d := by
  have hx0 := (mem_coordinateBox x).mp hx
  have hd0 : 0≤dist c d := dist_nonneg
  have hprod0 : 0≤(m : ℝ)*(H : ℝ) :=
    mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg H)
  have hlarge : dist c d≤(1+(m : ℝ)*(H : ℝ))*dist c d := by
    have h := mul_nonneg hprod0 hd0
    nlinarith only [h]
  have hcy (j : Fin m) : |c.1.2 j-d.1.2 j|≤dist c d := by
    have h := (norm_le_pi_norm (c.1.2-d.1.2) j).trans
      ((norm_snd_le (c.1-d.1)).trans (norm_fst_le (c-d)))
    simpa only [dist_eq_norm,Real.norm_eq_abs,Pi.sub_apply] using h
  have hcz : |c.2-d.2|≤dist c d := by
    have h := norm_snd_le (c-d)
    change ‖c.2-d.2‖≤‖c-d‖ at h
    simpa only [dist_eq_norm,Real.norm_eq_abs] using h
  have hsum :
      |∑j : Fin m, (x.1.1 j*(c.1.2 j-d.1.2 j))|≤
        (m : ℝ)*(H : ℝ)*dist c d := by
    calc
      _≤∑j : Fin m, |x.1.1 j*(c.1.2 j-d.1.2 j)| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (Finset.univ : Finset (Fin m))
            (fun j => x.1.1 j*(c.1.2 j-d.1.2 j)))
      _≤∑_j : Fin m, (H : ℝ)*dist c d := by
        apply Finset.sum_le_sum
        intro j _hj
        rw [abs_mul]
        exact mul_le_mul (hx0.1 j) (hcy j) (abs_nonneg _) (Nat.cast_nonneg H)
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul]; ring
  rw [dist_eq_norm]
  apply norm_prod_le_iff.mpr
  constructor
  · rw [coordinateRightTranslation_horizontal_sub]
    exact (norm_fst_le (c-d)).trans (by simpa only [dist_eq_norm] using hlarge)
  · change |(coordinateRightTranslation c x).2-
      (coordinateRightTranslation d x).2|≤_
    rw [coordinateRightTranslation_central_sub]
    have htri := abs_add_le (c.2-d.2)
      (∑j : Fin m, (x.1.1 j*(c.1.2 j-d.1.2 j)))
    nlinarith only [htri,hcz,hsum]

theorem tileRightAction_limit_error_le {m H : ℕ} {r : ℝ} (hr : 0<r)
    (a : Lattice.Point m) (b x : CoordinateSpace m) (hx : x∈coordinateBox m H) :
    dist (tileRightAction r a x) (coordinateRightTranslation b x)≤
      tileActionError r a+
        (1+(m : ℝ)*(H : ℝ))*dist (normalizedLatticePoint r a) b := by
  exact (dist_triangle _ (coordinateRightTranslation (normalizedLatticePoint r a) x) _).trans
    (add_le_add (tileRightAction_dist_le hr a x)
      (coordinateRightTranslation_parameter_dist_le _ b x hx))

theorem tendsto_tileActionBoxError {m : ℕ}
    (r : ℕ→ℕ) (a : ℕ→Lattice.Point m) (b : CoordinateSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hb : Tendsto (fun j => normalizedLatticePoint (r j : ℝ) (a j)) atTop (𝓝 b))
    (H : ℕ) :
    Tendsto (fun j => tileActionError (r j : ℝ) (a j)+
      (1+(m : ℝ)*(H : ℝ))*dist (normalizedLatticePoint (r j : ℝ) (a j)) b)
      atTop (𝓝 0) := by
  have hdist := tendsto_iff_dist_tendsto_zero.mp hb
  have hparam : Tendsto (fun j =>
      (1+(m : ℝ)*(H : ℝ))*dist (normalizedLatticePoint (r j : ℝ) (a j)) b)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hdist
  simpa only [add_zero] using
    (tendsto_tileActionError r a b hr hrTop hb).add hparam

theorem uniform_coordinateRightTranslation_on_box {m : ℕ}
    (c : ℕ→CoordinateSpace m) (b : CoordinateSpace m)
    (hb : Tendsto c atTop (𝓝 b)) (H : ℕ) :
    ∀ε : ℝ,0<ε→∀ᶠj in atTop,∀x∈coordinateBox m H,
      dist (coordinateRightTranslation (c j) x) (coordinateRightTranslation b x)<ε := by
  intro ε hε
  have hdist := tendsto_iff_dist_tendsto_zero.mp hb
  have hlim : Tendsto (fun j => (1+(m : ℝ)*(H : ℝ))*dist (c j) b)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hdist
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj
  intro x hx
  exact (coordinateRightTranslation_parameter_dist_le (c j) b x hx).trans_lt hj

theorem uniform_tileRightAction_on_box {m : ℕ}
    (r : ℕ→ℕ) (a : ℕ→Lattice.Point m) (b : CoordinateSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hb : Tendsto (fun j => normalizedLatticePoint (r j : ℝ) (a j)) atTop (𝓝 b))
    (H : ℕ) :
    ∀ε : ℝ,0<ε→∀ᶠj in atTop,∀x∈coordinateBox m H,
      dist (tileRightAction (r j : ℝ) (a j) x) (coordinateRightTranslation b x)<ε := by
  intro ε hε
  have hlim := tendsto_tileActionBoxError r a b hr hrTop hb H
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with j hj
  intro x hx
  have hrj : 0<(r j : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
  exact (tileRightAction_limit_error_le hrj (a j) b x hx).trans_lt hj

theorem tileRightAction_common_box {m : ℕ}
    (r : ℕ→ℕ) (a : ℕ→Lattice.Point m) (b : CoordinateSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hb : Tendsto (fun j => normalizedLatticePoint (r j : ℝ) (a j)) atTop (𝓝 b))
    (H : ℕ) :
    ∃K : ℕ,1≤K ∧
      (∀j,MapsTo (tileRightAction (r j : ℝ) (a j))
        (coordinateBox m H) (coordinateBox m K)) ∧
      MapsTo (coordinateRightTranslation b) (coordinateBox m H) (coordinateBox m K) := by
  let M : ℕ→ℝ := fun j => tileActionError (r j : ℝ) (a j)+
    (1+(m : ℝ)*(H : ℝ))*dist (normalizedLatticePoint (r j : ℝ) (a j)) b
  have hM : Tendsto M atTop (𝓝 0) :=
    tendsto_tileActionBoxError r a b hr hrTop hb H
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto M hM).exists_norm_le
  have hMle (j : ℕ) : M j≤R := by
    have h := hR (M j) (Set.mem_range_self j)
    exact (le_abs_self (M j)).trans (by simpa only [Real.norm_eq_abs] using h)
  obtain ⟨R0,hR0⟩ :=
    ((isCompact_coordinateBox m H).image
      (contDiff_coordinateRightTranslation b).continuous).isBounded.exists_norm_le
  have hfixed (x : CoordinateSpace m) (hx : x∈coordinateBox m H) :
      ‖coordinateRightTranslation b x‖≤R0 :=
    hR0 _ ⟨x,hx,rfl⟩
  obtain ⟨K,hKlarge⟩ := exists_nat_ge (max (R+R0) (max R0 1))
  have hKreal : (1 : ℝ)≤(K : ℝ) :=
    (le_max_right R0 1).trans ((le_max_right (R+R0) (max R0 1)).trans hKlarge)
  have hK : 1≤K := by exact_mod_cast hKreal
  have hKsum : R+R0≤(K : ℝ) :=
    (le_max_left (R+R0) (max R0 1)).trans hKlarge
  have hKfixed : R0≤(K : ℝ) :=
    (le_max_left R0 1).trans ((le_max_right (R+R0) (max R0 1)).trans hKlarge)
  refine ⟨K,hK,?_,?_⟩
  · intro j x hx
    apply norm_le_mem_coordinateBox hK
    have hrj : 0<(r j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
    have hdist := tileRightAction_limit_error_le hrj (a j) b x hx
    have hn :
        ‖tileRightAction (r j : ℝ) (a j) x‖≤
          dist (tileRightAction (r j : ℝ) (a j) x) (coordinateRightTranslation b x)+
            ‖coordinateRightTranslation b x‖ := by
      calc
        _=‖(tileRightAction (r j : ℝ) (a j) x-coordinateRightTranslation b x)+
            coordinateRightTranslation b x‖ := by congr 1; abel
        _≤_ := by
          simpa only [dist_eq_norm] using
            (norm_add_le (tileRightAction (r j : ℝ) (a j) x-coordinateRightTranslation b x)
              (coordinateRightTranslation b x))
    exact hn.trans ((add_le_add (hdist.trans (hMle j)) (hfixed x hx)).trans hKsum)
  · intro x hx
    exact norm_le_mem_coordinateBox hK (coordinateRightTranslation b x)
      ((hfixed x hx).trans hKfixed)

/-- The actual hypotheses needed later for a varying-map local L1 theorem.
No L1 composition conclusion is used or asserted here. -/
theorem tileRightAction_structural_limits {m : ℕ}
    (r : ℕ→ℕ) (a : ℕ→Lattice.Point m) (b : CoordinateSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop)
    (hb : Tendsto (fun j => normalizedLatticePoint (r j : ℝ) (a j)) atTop (𝓝 b)) :
    (∀j,MeasurePreserving (tileRightAction (r j : ℝ) (a j))
      (volume : Measure (CoordinateSpace m)) volume) ∧
    MeasurePreserving (coordinateRightTranslation b)
      (volume : Measure (CoordinateSpace m)) volume ∧
    (∀H : ℕ,∃K : ℕ,1≤K ∧
      (∀j,MapsTo (tileRightAction (r j : ℝ) (a j))
        (coordinateBox m H) (coordinateBox m K)) ∧
      MapsTo (coordinateRightTranslation b) (coordinateBox m H) (coordinateBox m K)) ∧
    (∀H : ℕ,∀ε : ℝ,0<ε→∀ᶠj in atTop,∀x∈coordinateBox m H,
      dist (tileRightAction (r j : ℝ) (a j) x) (coordinateRightTranslation b x)<ε) := by
  refine ⟨?_,coordinateRightTranslation_measurePreserving b,?_,?_⟩
  · intro j
    have hrj : 0<(r j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
    exact tileRightAction_measurePreserving hrj (a j)
  · intro H
    exact tileRightAction_common_box r a b hr hrTop hb H
  · intro H
    exact uniform_tileRightAction_on_box r a b hr hrTop hb H

end
end RicciVerification.HeisenbergTileRightActionLimits

#print axioms RicciVerification.HeisenbergTileRightActionLimits.normalizedLatticePoint
#print axioms RicciVerification.HeisenbergTileRightActionLimits.horizontalSize
#print axioms RicciVerification.HeisenbergTileRightActionLimits.continuous_horizontalSize
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tileActionError
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tileActionError_nonneg
#print axioms RicciVerification.HeisenbergTileRightActionLimits.coordinateSpace_dist_of_horizontal_eq
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tileRightAction_dist_le
#print axioms RicciVerification.HeisenbergTileRightActionLimits.normalizedLatticePoint_horizontalSize
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tileActionError_eq_horizontalSize
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tendsto_tileActionError
#print axioms RicciVerification.HeisenbergTileRightActionLimits.coordinateRightTranslation_horizontal_sub
#print axioms RicciVerification.HeisenbergTileRightActionLimits.coordinateRightTranslation_central_sub
#print axioms RicciVerification.HeisenbergTileRightActionLimits.coordinateRightTranslation_parameter_dist_le
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tileRightAction_limit_error_le
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tendsto_tileActionBoxError
#print axioms RicciVerification.HeisenbergTileRightActionLimits.uniform_coordinateRightTranslation_on_box
#print axioms RicciVerification.HeisenbergTileRightActionLimits.uniform_tileRightAction_on_box
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tileRightAction_common_box
#print axioms RicciVerification.HeisenbergTileRightActionLimits.tileRightAction_structural_limits