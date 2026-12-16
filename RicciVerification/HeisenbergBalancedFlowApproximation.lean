module

public import RicciVerification.HeisenbergTileRightActionLimits
public import RicciVerification.LatticeBalancedDirections
public import RicciVerification.LatticeBalancedWordBounds
public import RicciVerification.HeisenbergSymmetricFlow
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual balanced integer steps approximate every fixed real horizontal flow.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream balanced directions, symmetric coordinates,
horizontal exponentials, sampling and local L1 planning, and is excluded
from independent complete-body reviews of this implementation. The
author ran no Lean, SSH, native checks, logs or Comparator.

For every signed real scalar s and positive real r, floor(r*s/2) gives
the actual rounded coordinate 2*floor(r*s/2)/r, within 2/r of s.
There is no positivity assumption on s, on a horizontal component, or on
the fixed time. The actual balanced lattice step has the exact integral
quadratic central correction. Its normalized realification is exactly
the actual horizontal exponential of the rounded horizontal vector.
The algebraic identity also holds at r=0 using total real division;
approximation and radius bounds retain r>0.

For every natural rank, including zero, natural radii at least one
tending to infinity give convergence to the actual pointEquiv of
horizontalExp(t*v). The topology is the owned finite product topology;
no topology or measure instance is installed on raw HeisenbergPoint.
For H5, a single C>=1 depending on the fixed real direction and time is
chosen BEFORE all natural r>=1. Both integer direction vectors satisfy
natAbs<=C*r, and the existing actual balanced-step word construction
then gives membership in wordBall 2 (26*C*r). No word-length premise is
assumed and no unsigned-coordinate restriction is added.

This is a geometric sampling supplier, not a vanishing-defect,
monotonicity, phase/classification or Naor--Young theorem. The owned
balanced subgroup and radius-26 word proofs retain primary authorship;
the symmetric-flow and coordinate suppliers retain separately recorded
draft/primary provenance. Canonical floor proofs retain Mario Carneiro's
and Kevin Kappelmann's Apache2 attribution. Specific limits retain
Sebastien Gouezel's, Johannes Holzl's, Yury Kudryashov's and Patrick
Massot's attribution. Finite-Pi/product convergence, finite sums, casts,
norm bounds and ordered algebra retain the pinned Lean/Mathlib original
contributors' attribution through the explicit imports. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

open Set Filter
open scoped BigOperators Topology

namespace RicciVerification.HeisenbergBalancedFlowApproximation
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergTileRightActionLimits
open HeisenbergSymmetricCoordinates HeisenbergSymmetricFlow

def floorCoord (r s : ℝ) : ℤ := Int.floor (r*s/2)

def roundedCoord (r s : ℝ) : ℝ := 2*(floorCoord r s : ℝ)/r

def roundedHorizontal {m : ℕ} (r : ℝ) (v : HorizontalSpace m) :
    HorizontalSpace m :=
  (fun j => roundedCoord r (v.1 j),fun j => roundedCoord r (v.2 j))

def balancedApproximation {m : ℕ} (r : ℝ) (v : HorizontalSpace m) :
    Lattice.Point m :=
  Lattice.balancedStep (fun j => floorCoord r (v.1 j))
    (fun j => floorCoord r (v.2 j))

theorem roundedCoord_error {r : ℝ} (hr : 0<r) (s : ℝ) :
    |roundedCoord r s-s|≤2/r := by
  have hlo := Int.floor_le (r*s/2)
  have hhi := Int.lt_floor_add_one (r*s/2)
  have hd : |2*(floorCoord r s : ℝ)-r*s|≤2 := by
    unfold floorCoord
    exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩
  have he : roundedCoord r s-s=(2*(floorCoord r s : ℝ)-r*s)/r := by
    unfold roundedCoord
    field_simp [hr.ne'] <;> ring
  rw [he,abs_div,abs_of_pos hr]
  exact div_le_div_of_nonneg_right hd hr.le

theorem floorCoord_abs_le {r : ℝ} (hr : 0<r) (s : ℝ) :
    |(floorCoord r s : ℝ)|≤r*|s|/2+1 := by
  have hlo := Int.floor_le (r*s/2)
  have hhi := Int.lt_floor_add_one (r*s/2)
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le s) hr.le
  have hpos := mul_le_mul_of_nonneg_left (le_abs_self s) hr.le
  unfold floorCoord
  apply abs_le.mpr
  constructor <;> nlinarith only [hlo,hhi,hneg,hpos]

theorem tendsto_roundedCoord (r : ℕ→ℕ) (s : ℝ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop) :
    Tendsto (fun j => roundedCoord (r j : ℝ) s) atTop (𝓝 s) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbound (j : ℕ) :
      dist (roundedCoord (r j : ℝ) s) s≤2/(r j : ℝ) := by
    have hrj : 0<(r j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr j))
    simpa only [dist_eq_norm,Real.norm_eq_abs] using roundedCoord_error hrj s
  exact squeeze_zero (fun j => dist_nonneg) hbound
    ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp hrTop)

theorem tendsto_roundedHorizontal {m : ℕ} (r : ℕ→ℕ)
    (v : HorizontalSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop) :
    Tendsto (fun j => roundedHorizontal (r j : ℝ) v) atTop (𝓝 v) := by
  have hx : Tendsto (fun j => fun l : Fin m => roundedCoord (r j : ℝ) (v.1 l))
      atTop (𝓝 v.1) :=
    tendsto_pi_nhds.mpr (fun l => tendsto_roundedCoord r (v.1 l) hr hrTop)
  have hy : Tendsto (fun j => fun l : Fin m => roundedCoord (r j : ℝ) (v.2 l))
      atTop (𝓝 v.2) :=
    tendsto_pi_nhds.mpr (fun l => tendsto_roundedCoord r (v.2 l) hr hrTop)
  exact hx.prodMk_nhds hy

theorem continuous_coordinateHorizontalExp (m : ℕ) :
    Continuous (fun v : HorizontalSpace m => pointEquiv m (horizontalExp v)) := by
  change Continuous (fun v : HorizontalSpace m => (v,(∑j : Fin m, v.1 j*v.2 j)/2))
  fun_prop

theorem normalized_balancedStep_eq_horizontalExp {m : ℕ}
    (r : ℝ) (u w : Fin m→ℤ) :
    normalizedLatticePoint r (Lattice.balancedStep u w)=
      pointEquiv m (horizontalExp
        ((fun j => 2*(u j : ℝ)/r),(fun j => 2*(w j : ℝ)/r))) := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change r⁻¹*((2*1*u j : ℤ) : ℝ)=2*(u j : ℝ)/r
      push_cast
      rw [div_eq_mul_inv]
      ring
    · funext j
      change r⁻¹*((2*1*w j : ℤ) : ℝ)=2*(w j : ℝ)/r
      push_cast
      rw [div_eq_mul_inv]
      ring
  · change (r⁻¹)^2*((2*1*1*(∑j : Fin m, u j*w j) : ℤ) : ℝ)=
      (∑j : Fin m, ((2*(u j : ℝ)/r)*(2*(w j : ℝ)/r)))/2
    push_cast
    calc
      _=∑j : Fin m, ((2*(r⁻¹)^2)*((u j : ℝ)*(w j : ℝ))) := by
        rw [←Finset.mul_sum]
        ring
      _=_ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _hj
        simp only [div_eq_mul_inv]
        ring

theorem normalized_balancedApproximation {m : ℕ} (r : ℝ)
    (v : HorizontalSpace m) :
    normalizedLatticePoint r (balancedApproximation r v)=
      pointEquiv m (horizontalExp (roundedHorizontal r v)) :=
  normalized_balancedStep_eq_horizontalExp r
    (fun j => floorCoord r (v.1 j)) (fun j => floorCoord r (v.2 j))

theorem normalized_balancedApproximation_tendsto {m : ℕ}
    (r : ℕ→ℕ) (v : HorizontalSpace m)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop) :
    Tendsto (fun j => normalizedLatticePoint (r j : ℝ)
      (balancedApproximation (r j : ℝ) v)) atTop
      (𝓝 (pointEquiv m (horizontalExp v))) := by
  have h := ((continuous_coordinateHorizontalExp m).tendsto v).comp
    (tendsto_roundedHorizontal r v hr hrTop)
  have he :
      (fun j => normalizedLatticePoint (r j : ℝ) (balancedApproximation (r j : ℝ) v))=
      (fun j => pointEquiv m (horizontalExp (roundedHorizontal (r j : ℝ) v))) :=
    funext (fun j => normalized_balancedApproximation (r j : ℝ) v)
  rw [he]
  exact h

/-- Every fixed signed time and real horizontal direction, including zero. -/
theorem normalized_balancedFlow_tendsto {m : ℕ}
    (r : ℕ→ℕ) (v : HorizontalSpace m) (t : ℝ)
    (hr : ∀j,1≤r j) (hrTop : Tendsto r atTop atTop) :
    Tendsto (fun j => normalizedLatticePoint (r j : ℝ)
      (Lattice.balancedStep
        (fun l => floorCoord (r j : ℝ) (t*v.1 l))
        (fun l => floorCoord (r j : ℝ) (t*v.2 l))))
      atTop (𝓝 (pointEquiv m (horizontalExp (t • v)))) := by
  change Tendsto (fun j => normalizedLatticePoint (r j : ℝ)
    (balancedApproximation (r j : ℝ) (t • v))) atTop
    (𝓝 (pointEquiv m (horizontalExp (t • v))))
  exact normalized_balancedApproximation_tendsto r (t • v) hr hrTop

theorem floorCoord_natAbs_le_natScale {r C : ℕ} (hr : 1≤r)
    (s : ℝ) (hC : |s|/2+1≤(C : ℝ)) :
    (floorCoord (r : ℝ) s).natAbs≤C*r := by
  have hrR : (1 : ℝ)≤(r : ℝ) := by exact_mod_cast hr
  have hrp : 0<(r : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ)<1) hrR
  have hf := floorCoord_abs_le hrp s
  have hm := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg r)
  have habs : |(floorCoord (r : ℝ) s : ℝ)|≤(C : ℝ)*(r : ℝ) := by
    nlinarith only [hf,hm,hrR]
  have hcast : ((floorCoord (r : ℝ) s).natAbs : ℝ)≤((C*r : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,Nat.cast_mul]
    exact habs
  exact_mod_cast hcast

/-- One C is fixed before every natural scale, uniformly over both coordinate vectors. -/
theorem exists_floorDirections_natAbs_bound {m : ℕ} (v : HorizontalSpace m) :
    ∃C : ℕ,1≤C ∧ ∀r : ℕ,1≤r→
      (∀j : Fin m,(floorCoord (r : ℝ) (v.1 j)).natAbs≤C*r) ∧
      (∀j : Fin m,(floorCoord (r : ℝ) (v.2 j)).natAbs≤C*r) := by
  obtain ⟨C,hClarge⟩ := exists_nat_ge (max (‖v‖/2+1) 1)
  have hCnorm : ‖v‖/2+1≤(C : ℝ) :=
    (le_max_left (‖v‖/2+1) 1).trans hClarge
  have hCone : (1 : ℝ)≤(C : ℝ) :=
    (le_max_right (‖v‖/2+1) 1).trans hClarge
  have hC : 1≤C := by exact_mod_cast hCone
  have hx (j : Fin m) : |v.1 j|≤‖v‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm v.1 j).trans (norm_fst_le v)
  have hy (j : Fin m) : |v.2 j|≤‖v‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm v.2 j).trans (norm_snd_le v)
  refine ⟨C,hC,?_⟩
  intro r hr
  constructor
  · intro j
    exact floorCoord_natAbs_le_natScale hr (v.1 j) (by linarith only [hx j,hCnorm])
  · intro j
    exact floorCoord_natAbs_le_natScale hr (v.2 j) (by linarith only [hy j,hCnorm])

/-- The actual H5 word bound, with C chosen before all natural radii. -/
theorem exists_balancedFlow_wordBound (v : HorizontalSpace 2) (t : ℝ) :
    ∃C : ℕ,1≤C ∧ ∀r : ℕ,1≤r→
      (∀j : Fin 2,(floorCoord (r : ℝ) (t*v.1 j)).natAbs≤C*r) ∧
      (∀j : Fin 2,(floorCoord (r : ℝ) (t*v.2 j)).natAbs≤C*r) ∧
      Lattice.balancedStep
        (fun j => floorCoord (r : ℝ) (t*v.1 j))
        (fun j => floorCoord (r : ℝ) (t*v.2 j))∈Lattice.wordBall 2 (26*C*r) := by
  obtain ⟨C,hC,hfloors⟩ := exists_floorDirections_natAbs_bound (t • v)
  refine ⟨C,hC,?_⟩
  intro r hr
  have hu : ∀j : Fin 2,(floorCoord (r : ℝ) (t*v.1 j)).natAbs≤C*r :=
    (hfloors r hr).1
  have hw : ∀j : Fin 2,(floorCoord (r : ℝ) (t*v.2 j)).natAbs≤C*r :=
    (hfloors r hr).2
  have hCr : 1≤C*r := by simpa only [Nat.one_mul] using Nat.mul_le_mul hC hr
  refine ⟨hu,hw,?_⟩
  have hword := Lattice.balancedStep_mem_wordBall
    (fun j => floorCoord (r : ℝ) (t*v.1 j))
    (fun j => floorCoord (r : ℝ) (t*v.2 j)) hCr hu hw
  simpa only [Nat.mul_assoc] using hword

end
end RicciVerification.HeisenbergBalancedFlowApproximation

#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.floorCoord
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.roundedCoord
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.roundedHorizontal
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.balancedApproximation
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.roundedCoord_error
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.floorCoord_abs_le
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.tendsto_roundedCoord
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.tendsto_roundedHorizontal
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.continuous_coordinateHorizontalExp
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.normalized_balancedStep_eq_horizontalExp
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.normalized_balancedApproximation
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.normalized_balancedApproximation_tendsto
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.normalized_balancedFlow_tendsto
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.floorCoord_natAbs_le_natScale
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.exists_floorDirections_natAbs_bound
#print axioms RicciVerification.HeisenbergBalancedFlowApproximation.exists_balancedFlow_wordBound