module

public import RicciVerification.PointedGrowingWarpBounds
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Explicit scalar comparison factors for the source's exact expanding
charts. Their limits are proved from inverse powers of n; no uniform
metric convergence on an expanding set is used as a hypothesis. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Pointed
noncomputable section

 def growingScaleLoss (n : ℕ) : ℝ := ((n : ℝ)^58)⁻¹/6
 def growingScaleFloor (n : ℕ) : ℝ := 1-growingScaleLoss n
 def growingAFactor (n : ℕ) : ℝ := (growingScaleFloor n^2)^(-(1:ℝ)/8)
 def growingBFactor (n : ℕ) : ℝ := (growingScaleFloor n^2)^(-(5:ℝ)/4)
 def growingQFactor (n : ℕ) : ℝ := ((1+((n : ℝ)^8)⁻¹)^2)⁻¹
 def growingCFactor (n : ℕ) : ℝ := growingBFactor n+4*((n : ℝ)^7)⁻¹
 def growingThetaFactor (n : ℕ) : ℝ := ((n : ℝ)^4)⁻¹/2

 theorem growingScaleFloor_bounds {n : ℕ} (hn : 2 ≤ n) :
    (5/6 : ℝ) ≤ growingScaleFloor n ∧ growingScaleFloor n ≤ 1 := by
  have hn1 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn)
  have hp : (1:ℝ) ≤ (n : ℝ)^58 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn1 58
    norm_num at h
    exact h
  have hi : ((n : ℝ)^58)⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ (by norm_num : (0:ℝ) < 1) hp
  have hi0 : 0 ≤ ((n : ℝ)^58)⁻¹ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) _)
  dsimp only [growingScaleFloor,growingScaleLoss]
  constructor <;> linarith only [hi,hi0]

 theorem growingScaleFloor_le_radialScale {p m n : ℕ} (hn : 2 ≤ n)
    (q : Cartesian.Space p m) (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    growingScaleFloor n ≤ PoleRegularity.radialScale (poleParameters (Compact.κ (growingCap n),q)) := by
  have he := (abs_le.mp (growing_radial_scale_error hn q hq)).1
  dsimp only [growingScaleFloor,growingScaleLoss]
  linarith only [he]

 theorem growing_capA_bounds {p m n : ℕ} (hn : 2 ≤ n) (q : Cartesian.Space p m)
    (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    Cartesian.horizontalWeight q ≤ capA (Compact.κ (growingCap n),q) ∧
      capA (Compact.κ (growingCap n),q) ≤ growingAFactor n*Cartesian.horizontalWeight q := by
  have hs := growing_radial_scale_bounds hn q hq
  have hs0 : 0 < PoleRegularity.radialScale (poleParameters (Compact.κ (growingCap n),q)) := by linarith only [hs.1]
  have hf0 : 0 < growingScaleFloor n := by linarith only [(growingScaleFloor_bounds hn).1]
  have hsq := pow_le_pow_left₀ hf0.le (growingScaleFloor_le_radialScale hn q hq) 2
  have hfac := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hf0) hsq
    (by norm_num : (-(1:ℝ)/8) ≤ 0)
  have hb := capA_bounds_of_radialScale (Compact.κ (growingCap n),q) hs0 hs.2
  exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_right hfac (Cartesian.horizontalWeight_pos q).le)⟩

 theorem growing_capB_bounds {p m n : ℕ} (hn : 2 ≤ n) (q : Cartesian.Space p m)
    (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    Cartesian.centralWeight q ≤ capB (Compact.κ (growingCap n),q) ∧
      capB (Compact.κ (growingCap n),q) ≤ growingBFactor n*Cartesian.centralWeight q := by
  have hs := growing_radial_scale_bounds hn q hq
  have hs0 : 0 < PoleRegularity.radialScale (poleParameters (Compact.κ (growingCap n),q)) := by linarith only [hs.1]
  have hf0 : 0 < growingScaleFloor n := by linarith only [(growingScaleFloor_bounds hn).1]
  have hsq := pow_le_pow_left₀ hf0.le (growingScaleFloor_le_radialScale hn q hq) 2
  have hfac := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hf0) hsq
    (by norm_num : (-(5:ℝ)/4) ≤ 0)
  have hb := capB_bounds_of_radialScale (Compact.κ (growingCap n),q) hs0 hs.2
  exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_right hfac (Cartesian.centralWeight_pos q).le)⟩

 theorem growing_central_ratio_bounds {p m n : ℕ} (hn : 2 ≤ n) (q : Cartesian.Space p m)
    (hq : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    1 ≤ (capB (Compact.κ (growingCap n),q)+Compact.κ (growingCap n))/Cartesian.centralWeight q ∧
      (capB (Compact.κ (growingCap n),q)+Compact.κ (growingCap n))/Cartesian.centralWeight q ≤
        growingCFactor n := by
  have hb := growing_capB_bounds hn q hq
  have hk := growing_kappa_div_centralWeight hn q hq
  have hk0 := (Compact.κ_pos (growingCap_pos hn)).le
  have hb0 := Cartesian.centralWeight_pos q
  constructor
  · exact (one_le_div hb0).2 (by linarith only [hb.1,hk0])
  · rw [add_div]
    exact add_le_add ((div_le_iff₀ hb0).2 hb.2) hk

 theorem tendsto_growing_inv_pow {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => ((n : ℝ)^k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)

 theorem tendsto_growingScaleFloor : Tendsto growingScaleFloor atTop (𝓝 1) := by
  unfold growingScaleFloor growingScaleLoss
  have h := (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub ((tendsto_growing_inv_pow (k := 58) (by decide)).div_const 6)
  simpa only [growingScaleFloor,growingScaleLoss,zero_div,sub_zero] using h

 theorem tendsto_growingAFactor : Tendsto growingAFactor atTop (𝓝 1) := by
  unfold growingAFactor
  have h := (tendsto_growingScaleFloor.pow 2).rpow_const (p := (-(1:ℝ)/8))
    (Or.inl (by norm_num : (1:ℝ)^2 ≠ 0))
  simpa only [growingAFactor,one_pow,Real.one_rpow] using h

 theorem tendsto_growingBFactor : Tendsto growingBFactor atTop (𝓝 1) := by
  unfold growingBFactor
  have h := (tendsto_growingScaleFloor.pow 2).rpow_const (p := (-(5:ℝ)/4))
    (Or.inl (by norm_num : (1:ℝ)^2 ≠ 0))
  simpa only [growingBFactor,one_pow,Real.one_rpow] using h

 theorem tendsto_growingQFactor : Tendsto growingQFactor atTop (𝓝 1) := by
  unfold growingQFactor
  have h := ((show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).add (tendsto_growing_inv_pow (k := 8) (by decide))).pow 2
  have hi := h.inv₀ (by norm_num : (1+(0:ℝ))^2 ≠ 0)
  simpa only [growingQFactor,add_zero,one_pow,inv_one] using hi

 theorem tendsto_growingCFactor : Tendsto growingCFactor atTop (𝓝 1) := by
  unfold growingCFactor
  have h := tendsto_growingBFactor.add
    ((tendsto_growing_inv_pow (k := 7) (by decide)).const_mul 4)
  simpa only [growingCFactor,mul_zero,add_zero] using h

 theorem tendsto_growingThetaFactor : Tendsto growingThetaFactor atTop (𝓝 0) := by
  unfold growingThetaFactor
  have h := (tendsto_growing_inv_pow (k := 4) (by decide)).div_const 2
  simpa only [growingThetaFactor,zero_div] using h

 theorem growing_coefficient_factors_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      1-δ ≤ growingScaleFloor n^2 ∧ growingAFactor n^2 ≤ 1+δ ∧
        1-δ ≤ growingQFactor n ∧ growingCFactor n ≤ 1+δ ∧ growingThetaFactor n ≤ δ := by
  filter_upwards [
    (tendsto_growingScaleFloor.pow 2).eventually (Ioi_mem_nhds (by nlinarith : 1-δ < (1:ℝ)^2)),
    (tendsto_growingAFactor.pow 2).eventually (Iio_mem_nhds (by nlinarith : (1:ℝ)^2 < 1+δ)),
    tendsto_growingQFactor.eventually (Ioi_mem_nhds (by linarith : 1-δ < (1:ℝ))),
    tendsto_growingCFactor.eventually (Iio_mem_nhds (by linarith : (1:ℝ) < 1+δ)),
    tendsto_growingThetaFactor.eventually (Iio_mem_nhds hδ)] with n hP hA hQ hC hθ
  exact ⟨le_of_lt hP,le_of_lt hA,le_of_lt hQ,le_of_lt hC,le_of_lt hθ⟩

#print axioms growing_capA_bounds
#print axioms growing_capB_bounds
#print axioms growing_central_ratio_bounds
#print axioms growing_coefficient_factors_eventually

end
end RicciVerification.Pointed
