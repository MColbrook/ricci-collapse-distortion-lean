module

public import RicciVerification.PointedCentralWeightBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit polynomial lower bounds for the original source weights
on the exact growing radial domain. These control the added compact
central term kappa relative to the genuine complete metric coefficient. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Pointed
noncomputable section

 theorem growing_baseL_le {p m n : ℕ} (hn : 2 ≤ n) (q : Cartesian.Space p m)
    (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) : Cartesian.baseL q ≤ (n : ℝ)^8 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : (4 : ℝ) ≤ (n : ℝ)^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn2 2
    norm_num at h
    exact h
  have h3 : (8 : ℝ) ≤ (n : ℝ)^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn2 3
    norm_num at h
    exact h
  have h6 : (8 : ℝ)*(n : ℝ)^3 ≤ (n : ℝ)^6 := by
    calc
      _ ≤ (n : ℝ)^3*(n : ℝ)^3 :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg hn0 _)
      _ = _ := by ring
  have h8 : (4 : ℝ)*(n : ℝ)^6 ≤ (n : ℝ)^8 := by
    calc
      _ ≤ (n : ℝ)^2*(n : ℝ)^6 :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hn0 _)
      _ = _ := by ring
  have hfinish : 100+2*(n : ℝ)^3 ≤ (n : ℝ)^8 := by
    linarith only [h3,h6,h8]
  rw [Cartesian.baseL_eq_paperL_radius,← firstLinear_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  exact (Compact.paperL_le_linear (norm_nonneg _)).trans
    ((show 100+2*‖firstLinear p m q‖ ≤ 100+2*(n : ℝ)^3 by linarith only [hq]).trans hfinish)

 theorem growing_horizontalWeight_lower {p m n : ℕ} (hn : 2 ≤ n)
    (q : Cartesian.Space p m) (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    (n : ℝ)⁻¹ ≤ Cartesian.horizontalWeight q := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hb := Real.rpow_le_rpow_of_nonpos (Cartesian.baseL_pos q)
    (growing_baseL_le hn q hq) (by norm_num : (-(1:ℝ)/8) ≤ 0)
  have he : ((n : ℝ)^8)^(-(1:ℝ)/8) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast_mul hn0]
    norm_num [Real.rpow_neg_one]
  rw [he] at hb
  exact hb

 theorem growing_centralWeight_lower {p m n : ℕ} (hn : 2 ≤ n)
    (q : Cartesian.Space p m) (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    (4*(n : ℝ)^9)⁻¹ ≤ Cartesian.centralWeight q := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hn1 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn)
  have h6 : (1:ℝ) ≤ (n : ℝ)^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn1 6
    norm_num at h
    exact h
  have hq2 : ‖firstLinear p m q‖^2 ≤ (n : ℝ)^6 := by
    calc
      _ ≤ ((n : ℝ)^3)^2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
      _ = _ := by ring
  have hU : Cartesian.baseU q ≤ (2*(n : ℝ)^3)^2 := by
    change 1+Cartesian.radiusSquared q ≤ _
    rw [← firstLinear_norm_sq]
    nlinarith only [h6,hq2]
  have hroot := Real.sqrt_le_sqrt hU
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2*(n : ℝ)^3)] at hroot
  have hUl : (2*(n : ℝ)^3)⁻¹ ≤ (Cartesian.baseU q)^(-(1:ℝ)/2) := by
    rw [neg_div,Real.rpow_neg (Cartesian.baseU_pos q).le,← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr (Cartesian.baseU_pos q)) hroot
  have hLl : ((n : ℝ)^6)⁻¹ ≤ (Cartesian.baseL q)^(-(3:ℝ)/4) := by
    have hb := Real.rpow_le_rpow_of_nonpos (Cartesian.baseL_pos q)
      (growing_baseL_le hn q hq) (by norm_num : (-(3:ℝ)/4) ≤ 0)
    have he : ((n : ℝ)^8)^(-(3:ℝ)/4) = ((n : ℝ)^6)⁻¹ := by
      rw [← Real.rpow_natCast_mul hnpos.le]
      norm_num [Real.rpow_neg hnpos.le,Real.rpow_ofNat]
    rwa [he] at hb
  have hm := mul_le_mul hUl hLl (by positivity : 0 ≤ ((n : ℝ)^6)⁻¹)
    (Real.rpow_nonneg (Cartesian.baseU_pos q).le _)
  have hh := mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 1/2)
  change _ ≤ (1/2:ℝ)*
    ((Cartesian.baseU q)^(-(1:ℝ)/2)*(Cartesian.baseL q)^(-(3:ℝ)/4))
  convert hh using 1
  field_simp [hnpos.ne']
  ring

 theorem growing_kappa_div_centralWeight {p m n : ℕ} (hn : 2 ≤ n)
    (q : Cartesian.Space p m) (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    Compact.κ (growingCap n)/Cartesian.centralWeight q ≤ 4*((n : ℝ)^7)⁻¹ := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hb := growing_centralWeight_lower hn q hq
  have hinv := inv_anti₀ (by positivity : 0 < (4*(n : ℝ)^9)⁻¹) hb
  rw [inv_inv] at hinv
  calc
    _ = Compact.κ (growingCap n)*(Cartesian.centralWeight q)⁻¹ := div_eq_mul_inv _ _
    _ ≤ Compact.κ (growingCap n)*(4*(n : ℝ)^9) :=
      mul_le_mul_of_nonneg_left hinv (Compact.κ_pos (growingCap_pos hn)).le
    _ = _ := by rw [growingCap_kappa hn]; field_simp [hnpos.ne'] <;> ring

#print axioms growing_baseL_le
#print axioms growing_horizontalWeight_lower
#print axioms growing_centralWeight_lower
#print axioms growing_kappa_div_centralWeight

end
end RicciVerification.Pointed
