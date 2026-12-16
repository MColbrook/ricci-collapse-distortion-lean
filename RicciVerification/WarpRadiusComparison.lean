module

public import RicciVerification.WarpAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit finite-radius comparison for the literal source weights.
These are global inequalities for the exact paper functions, with no
regular-variation or geometric covering hypothesis. The real-power and
logarithm lemmas are reused from pinned Mathlib (Apache-2.0); the inverse-
power argument generalizes the checked Orbit.negative_power_compare_four.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.WarpComparison
noncomputable section

 theorem paperU_le_scaled {r s K : ℝ} (hr : 0≤r) (hs : 0≤s) (hK : 1≤K)
    (hsr : s≤K*r) : paperU s≤K ^ 2*paperU r := by
  have hK0 : 0≤K := by linarith
  have hKsq : 1≤K ^ 2 := by nlinarith
  have hsq := (sq_le_sq₀ hs (mul_nonneg hK0 hr)).mpr hsr
  dsimp [paperU]
  nlinarith only [hsq,hKsq]

 theorem paperL_le_scaled {r s K : ℝ} (hr : 0≤r) (hs : 0≤s) (hK : 1≤K)
    (hsr : s≤K*r) : paperL s≤K ^ 2*paperL r := by
  have hK0 : 0<K := by linarith
  have hKsq : 1≤K ^ 2 := by nlinarith
  have hlog := Real.log_le_log (paperU_pos s) (paperU_le_scaled hr hs hK hsr)
  rw [Real.log_mul (pow_ne_zero 2 hK0.ne') (paperU_pos r).ne'] at hlog
  have hlogK := Real.log_le_sub_one_of_pos (pow_pos hK0 2)
  have hL : 1≤paperL r := by linarith [paperL_ge_hundred r]
  have hdefr : paperL r=100+Real.log (paperU r) := rfl
  have hdefs : paperL s=100+Real.log (paperU s) := rfl
  nlinarith only [hlog,hlogK,hL,hKsq,hdefr,hdefs]

 /-- Inverse-power comparison with an explicit scale, using 0<=e<=1. -/
 theorem negative_power_compare {A B D e : ℝ} (hA : 0<A) (hB : 0<B)
    (hD : 1≤D) (hBA : B≤D*A) (he0 : 0≤e) (he1 : e≤1) :
    A ^ (-e)≤D*B ^ (-e) := by
  have hD0 : 0≤D := by linarith
  have hp := Real.rpow_le_rpow hB.le hBA he0
  rw [Real.mul_rpow hD0 hA.le] at hp
  have hm := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hD he1)
    (Real.rpow_pos_of_pos hA e).le
  have hr : B ^ e/A ^ e≤D :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hA e)).mpr (hp.trans hm)
  have hb := mul_le_mul_of_nonneg_right hr
    (inv_nonneg.mpr (Real.rpow_pos_of_pos hB e).le)
  rw [Real.rpow_neg hA.le,Real.rpow_neg hB.le]
  convert hb using 1 <;>
    field_simp [(Real.rpow_pos_of_pos hA e).ne',(Real.rpow_pos_of_pos hB e).ne']

 theorem paperA_le_scaled {r s K : ℝ} (hr : 0≤r) (hs : 0≤s) (hK : 1≤K)
    (hsr : s≤K*r) : paperA r≤K ^ 2*paperA s := by
  have hKsq : 1≤K ^ 2 := by nlinarith
  simpa only [paperA,neg_div] using
    negative_power_compare (paperL_pos r) (paperL_pos s) hKsq
      (paperL_le_scaled hr hs hK hsr) (by norm_num : (0:ℝ)≤1/8)
      (by norm_num : (1:ℝ)/8≤1)

 theorem paperB_le_scaled {r s K : ℝ} (hr : 0≤r) (hs : 0≤s) (hK : 1≤K)
    (hsr : s≤K*r) : paperB r≤K ^ 4*paperB s := by
  have hKsq : 1≤K ^ 2 := by nlinarith
  have hU := negative_power_compare (paperU_pos r) (paperU_pos s) hKsq
    (paperU_le_scaled hr hs hK hsr) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1:ℝ)/2≤1)
  have hL := negative_power_compare (paperL_pos r) (paperL_pos s) hKsq
    (paperL_le_scaled hr hs hK hsr) (by norm_num : (0:ℝ)≤3/4)
    (by norm_num : (3:ℝ)/4≤1)
  have hprod := mul_le_mul hU hL
    (Real.rpow_pos_of_pos (paperL_pos r) _).le
    (mul_nonneg (by positivity : 0≤K ^ 2) (Real.rpow_pos_of_pos (paperU_pos s) _).le)
  have hhalf := mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ)≤1/2)
  change (1/2:ℝ)*(paperU r ^ (-(1:ℝ)/2)*paperL r ^ (-(3:ℝ)/4))≤_
  dsimp only [paperB]
  convert hhalf using 1 <;> ring

 /-- Uniform smallness of the actual Heisenberg coupling on every radial
scale, including r=0. This later controls coordinate-cell central errors. -/
 theorem coupling_radial_bound {r : ℝ} (hr : 0≤r) :
    20*r*(paperB r/paperA r ^ 2)≤1 := by
  have hU : r ^ 2≤paperU r := by dsimp [paperU];linarith
  have hL : 100≤paperL r := paperL_ge_hundred r
  have hden : 0<4*paperU r*paperL r :=
    mul_pos (mul_pos (by norm_num) (paperU_pos r)) (paperL_pos r)
  have hdenBound : 400*r ^ 2≤4*paperU r*paperL r := by
    nlinarith only [hU,hL,mul_nonneg (paperU_pos r).le (show 0≤paperL r-100 by linarith)]
  have hsquare : (20*r*(paperB r/paperA r ^ 2)) ^ 2≤1 := by
    calc
      _ = (400*r ^ 2)*(paperB r/paperA r ^ 2) ^ 2 := by ring
      _ = (400*r ^ 2)/(4*paperU r*paperL r) := by rw [paper_structure_square];ring
      _ ≤ 1 := (div_le_one hden).mpr hdenBound
  nlinarith only [hsquare]

#print axioms paperU_le_scaled
#print axioms paperL_le_scaled
#print axioms negative_power_compare
#print axioms paperA_le_scaled
#print axioms paperB_le_scaled
#print axioms coupling_radial_bound
end
end RicciVerification.WarpComparison