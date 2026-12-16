module

public import RicciVerification.PointedCharts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The paper's exact growing cap parameter S=n^32 and coordinate box
with radial, horizontal and symmetric-central radii n^3,n^4,n^8.
This file proves injectivity of the actual native pointed map on that
box. Quantitative metric comparison and ambient-distance transfer are
separate remaining conclusions and are not assumed or asserted here. -/
@[expose] public section
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 def growingCap (n : ℕ) : ℝ := (n : ℝ)^32

 def growingChart {p m : ℕ} (n : ℕ) : Set (Cartesian.Space p m) :=
    {q | ‖firstLinear p m q‖ < (n : ℝ)^3 ∧
      ‖(hopfCoordinates q).1‖ < (n : ℝ)^4 ∧ |(hopfCoordinates q).2| < (n : ℝ)^8}

 theorem growingCap_pos {n : ℕ} (hn : 2 ≤ n) : 0 < growingCap n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  exact pow_pos hn' _

 theorem growingCap_kappa {n : ℕ} (hn : 2 ≤ n) :
    Compact.κ (growingCap n) = ((n : ℝ)^16)⁻¹ := by
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    Compact.κ (growingCap n) = (n : ℝ)^((32 : ℝ)*(-(1 : ℝ)/2)) :=
      (Real.rpow_natCast_mul hn' 32 (-(1 : ℝ)/2)).symm
    _ = (n : ℝ)^(-(16 : ℝ)) := by norm_num
    _ = ((n : ℝ)^16)⁻¹ := by rw [Real.rpow_neg hn',Real.rpow_ofNat]

 theorem growing_sphereMap_injOn {p m n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (sphereMap p m (growingCap n) (growingCap_pos hn)) (growingChart n) := by
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have h8 : (2 : ℝ) ≤ (n : ℝ)^8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2 8
    norm_num at h
    linarith
  have h16 : 2*(n : ℝ)^8 ≤ (n : ℝ)^16 := by
    have h := mul_nonneg (pow_nonneg hn0.le 8) (sub_nonneg.mpr h8)
    nlinarith only [h]
  have hperiod : Compact.κ (growingCap n)*((n : ℝ)^8-(-(n : ℝ)^8)) < Real.pi := by
    have h : Compact.κ (growingCap n)*((n : ℝ)^8-(-(n : ℝ)^8)) ≤ 1 := by
      rw [growingCap_kappa hn,mul_comm,← div_eq_mul_inv]
      apply (div_le_one (pow_pos hn0 16)).2
      linarith
    exact h.trans_lt hpi
  apply (sphereMap_injOn (p := p) (m := m) (growingCap_pos hn) hperiod).mono
  intro q hq
  have hrad : (growingCap n)⁻¹*(n : ℝ)^3 ≤ 1 := by
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_one (growingCap_pos hn)).2
      (pow_le_pow_right₀ hn1 (by decide : 3 ≤ 32))
  refine ⟨((mul_lt_mul_of_pos_left hq.1 (inv_pos.mpr (growingCap_pos hn))).trans_le hrad).trans
    hpi,?_⟩
  exact ⟨(abs_lt.mp hq.2.2).1.le,(abs_lt.mp hq.2.2).2.le⟩

#print axioms growingCap_kappa
#print axioms growing_sphereMap_injOn

end
end RicciVerification.Pointed
