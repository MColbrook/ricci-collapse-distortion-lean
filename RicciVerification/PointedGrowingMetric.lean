module

public import RicciVerification.PointedGrowingHopfBounds
public import RicciVerification.PointedPullbackIdentification
public import RicciVerification.QuadraticPerturbation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform comparison of the actual compact chart pullback with the
complete metric on the source's exact expanding chart S=n^32. Every
coefficient and one-form input is proved from the original formulas.
Fixed-compact convergence is not used to obtain this expanding estimate. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 theorem growing_poleEnergy_bounds {p m n : ℕ} (hn : 2 ≤ n)
    (q v : Cartesian.Space p m) (hr : ‖firstLinear p m q‖ ≤ (n : ℝ)^3) :
    growingScaleFloor n^2*poleEnergy (0,q) v ≤ poleEnergy (Compact.κ (growingCap n),q) v ∧
      poleEnergy (Compact.κ (growingCap n),q) v ≤ poleEnergy (0,q) v := by
  have hs := growing_radial_scale_bounds hn q hr
  have hs0 : 0 ≤ PoleRegularity.radialScale (poleParameters (Compact.κ (growingCap n),q)) := by
    linarith only [hs.1]
  have hf0 : 0 ≤ growingScaleFloor n := by linarith only [(growingScaleFloor_bounds hn).1]
  have hsq := pow_le_pow_left₀ hf0 (growingScaleFloor_le_radialScale hn q hr) 2
  have hp := pole_quadratic_bounds (Compact.κ (growingCap n),q) hs0 hs.2 v
  have hp' : PoleRegularity.radialScale (poleParameters (Compact.κ (growingCap n),q))^2*
      poleEnergy (0,q) v ≤ poleEnergy (Compact.κ (growingCap n),q) v ∧
      poleEnergy (Compact.κ (growingCap n),q) v ≤ poleEnergy (0,q) v := by
    simpa only [poleEnergy,capD_zero,capK_zero] using hp
  exact ⟨(mul_le_mul_of_nonneg_right hsq (poleEnergy_zero_nonneg q v)).trans hp'.1,hp'.2⟩

 theorem growing_pullbackTensor_of_factors {p m n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hF : 1-δ ≤ growingScaleFloor n^2 ∧ growingAFactor n^2 ≤ 1+δ ∧
      1-δ ≤ growingQFactor n ∧ growingCFactor n ≤ 1+δ ∧ growingThetaFactor n ≤ δ)
    (q v : Cartesian.Space p m)
    (hr : ‖firstLinear p m q‖ ≤ (n : ℝ)^3)
    (hw : ‖horizontalLinear p m q‖ ≤ (n : ℝ)^4) :
    (1-20*δ)*Cartesian.metricTensor q v v ≤ pullbackTensor (growingCap n) q v v ∧
      pullbackTensor (growingCap n) q v v ≤ (1+20*δ)*Cartesian.metricTensor q v v := by
  rcases hF with ⟨hPF,hAF,hQF,hCF,hθF⟩
  let κ := Compact.κ (growingCap n)
  let P := poleEnergy (0,q) v
  let H := horizontalEnergy (0,q) v
  let P' := poleEnergy (κ,q) v
  let H' := horizontalEnergy (κ,q) v
  let z := centralComponent (0,q) v
  let e := Cartesian.centralWeight q*(thetaForm (κ,q) v-thetaForm (0,q) v)
  let c := (capB (κ,q)+κ)/Cartesian.centralWeight q
  have hP : 0 ≤ P := poleEnergy_zero_nonneg q v
  have hH : 0 ≤ H := horizontalEnergy_zero_nonneg q v
  have hPb := growing_poleEnergy_bounds hn q v hr
  have hHb := growing_horizontalEnergy_bounds hn q v hr hw
  have hPlo : (1-δ)*P ≤ P' :=
    (mul_le_mul_of_nonneg_right hPF hP).trans hPb.1
  have hPhi : P' ≤ (1+δ)*P := hPb.2.trans (by
    nlinarith only [mul_nonneg hδ hP])
  have hHlo : (1-δ)*H ≤ H' :=
    (mul_le_mul_of_nonneg_right hQF hH).trans hHb.1
  have hHhi : H' ≤ (1+δ)*H :=
    hHb.2.trans (mul_le_mul_of_nonneg_right hAF hH)
  have hθ0 : 0 ≤ growingThetaFactor n := by dsimp only [growingThetaFactor]; positivity
  have hθ2 := pow_le_pow_left₀ hθ0 hθF 2
  have he : e^2 ≤ δ^2*H := (growing_theta_weighted_error_sq hn q v hw).trans
    (mul_le_mul_of_nonneg_right hθ2 hH)
  have hcb := growing_central_ratio_bounds hn q hr
  have hc1 : 1 ≤ c := hcb.1
  have hchi : c ≤ 1+δ := hcb.2.trans hCF
  have hcent : centralComponent (κ,q) v = c*(z+e) := by
    dsimp only [c,z,e]
    rw [centralComponent_zero]
    dsimp only [centralComponent]
    field_simp [(Cartesian.centralWeight_pos q).ne']
    ring
  have hsource : Cartesian.metricTensor q v v=P+H+z^2 := source_energy q v
  have htarget : pullbackTensor (growingCap n) q v v=P'+H'+c^2*(z+e)^2 := by
    rw [pullbackTensor_eq_family (growingCap_pos hn),family_self_energy,hcent,mul_pow]
  rw [hsource,htarget]
  exact Geometry.split_quadratic_perturbation hP hH hδ hδ1 hPlo hPhi hHlo hHhi he hc1 hchi

 theorem growing_pullbackTensor_eventually_relative_bounds {p m : ℕ}
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ @growingChart p m n, ∀ v : Cartesian.Space p m,
      (1-ε)*Cartesian.metricTensor q v v ≤ pullbackTensor (growingCap n) q v v ∧
        pullbackTensor (growingCap n) q v v ≤ (1+ε)*Cartesian.metricTensor q v v := by
  let δ : ℝ := min (ε/20) 1
  have hδ : 0 < δ := lt_min (div_pos hε (by norm_num)) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδeps : 20*δ ≤ ε := by
    have h := min_le_left (ε/20) (1:ℝ)
    dsimp only [δ]
    linarith only [h]
  filter_upwards [eventually_ge_atTop (2:ℕ),growing_coefficient_factors_eventually hδ] with n hn hF
  intro q hq v
  have hr : ‖firstLinear p m q‖ ≤ (n : ℝ)^3 := hq.1.le
  have hw : ‖horizontalLinear p m q‖ ≤ (n : ℝ)^4 := hq.2.1.le
  have hb := growing_pullbackTensor_of_factors hn hδ.le hδ1 hF q v hr hw
  have hg := Cartesian.metricTensor_nonneg q v
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [hδeps] : 1-ε ≤ 1-20*δ) hg).trans hb.1,
    hb.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hδeps] : 1+20*δ ≤ 1+ε) hg)⟩

 theorem growing_pullbackTensor_eventually_norm_square_bounds {p m : ℕ}
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ q ∈ @growingChart p m n, ∀ v : Cartesian.Space p m,
      pullbackTensor (growingCap n) q v v ≤ c^2*Cartesian.metricTensor q v v ∧
        Cartesian.metricTensor q v v ≤ c^2*pullbackTensor (growingCap n) q v v := by
  have hc2 : 1 < c^2 := by nlinarith
  have hc2pos : 0 < c^2 := zero_lt_one.trans hc2
  let ε : ℝ := min (c^2-1) ((c^2-1)/c^2)
  have hε : 0 < ε := lt_min (sub_pos.mpr hc2) (div_pos (sub_pos.mpr hc2) hc2pos)
  filter_upwards [growing_pullbackTensor_eventually_relative_bounds (p := p) (m := m) hε] with n hn
  intro q hq v
  have hb := hn q hq v
  have hg := Cartesian.metricTensor_nonneg q v
  have he1 : ε ≤ c^2-1 := min_le_left _ _
  have he2 : ε*c^2 ≤ c^2-1 := (le_div_iff₀ hc2pos).mp (min_le_right _ _)
  have hu : (1+ε)*Cartesian.metricTensor q v v ≤ c^2*Cartesian.metricTensor q v v :=
    mul_le_mul_of_nonneg_right (by linarith only [he1] : 1+ε ≤ c^2) hg
  have hf : 1 ≤ c^2*(1-ε) := by nlinarith only [he2]
  have hl : Cartesian.metricTensor q v v ≤ c^2*((1-ε)*Cartesian.metricTensor q v v) := by
    have h := mul_le_mul_of_nonneg_right hf hg
    nlinarith only [h]
  exact ⟨hb.2.trans hu,hl.trans (mul_le_mul_of_nonneg_left hb.1 hc2pos.le)⟩

#print axioms growing_poleEnergy_bounds
#print axioms growing_pullbackTensor_of_factors
#print axioms growing_pullbackTensor_eventually_relative_bounds
#print axioms growing_pullbackTensor_eventually_norm_square_bounds

end
end RicciVerification.Pointed
