module

import Mathlib.Tactic.NormNum

public import RicciVerification.PointedDifferential
public import RicciVerification.CompactTensorComparison
import Mathlib.Tactic.Linarith

/-! Actual fixed-compact metric comparison and eventual native pointed
chart embeddings. The parameterized genuine pullback limit and compact
coercivity supply every comparison hypothesis; none is assumed here. -/
@[expose] public section
open Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem pullbackTensor_eventually_relative_bounds {p m : ℕ}
    {K : Set (Cartesian.Space p m)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ q ∈ K, ∀ v : Cartesian.Space p m,
      (1-ε)*Cartesian.metricTensor q v v ≤ pullbackTensor S q v v ∧
        pullbackTensor S q v v ≤ (1+ε)*Cartesian.metricTensor q v v :=
  Geometry.compact_tensor_bounds_of_tendstoUniformlyOn hK Cartesian.metricTensor
    (Cartesian.metricTensor_contDiff p m).continuous.continuousOn
    (fun q _ v hv => Cartesian.metricTensor_positive q v hv) (fun S => pullbackTensor S)
    (pullbackTensor_uniform_limit hK) hε

 theorem pullbackTensor_eventually_norm_square_bounds {p m : ℕ}
    {K : Set (Cartesian.Space p m)} (hK : IsCompact K) {c : ℝ} (hC : 1 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ q ∈ K, ∀ v : Cartesian.Space p m,
      pullbackTensor S q v v ≤ c^2*Cartesian.metricTensor q v v ∧
        Cartesian.metricTensor q v v ≤ c^2*pullbackTensor S q v v := by
  have hC2 : 1 < c^2 := by nlinarith
  have hC2pos : 0 < c^2 := zero_lt_one.trans hC2
  let ε : ℝ := min (c^2-1) ((c^2-1)/c^2)
  have hε : 0 < ε := lt_min (sub_pos.mpr hC2) (div_pos (sub_pos.mpr hC2) hC2pos)
  filter_upwards [pullbackTensor_eventually_relative_bounds hK hε] with S hS
  intro q hq v
  have hb := hS q hq v
  have hg := Cartesian.metricTensor_nonneg q v
  have he1 : ε ≤ c^2-1 := min_le_left _ _
  have he2 : ε*c^2 ≤ c^2-1 := (le_div_iff₀ hC2pos).mp (min_le_right _ _)
  have hupper : (1+ε)*Cartesian.metricTensor q v v ≤ c^2*Cartesian.metricTensor q v v :=
    mul_le_mul_of_nonneg_right (by linarith : 1+ε ≤ c^2) hg
  have hfactor : 1 ≤ c^2*(1-ε) := by nlinarith only [he2]
  have hstart : Cartesian.metricTensor q v v ≤
      c^2*((1-ε)*Cartesian.metricTensor q v v) := by
    have h := mul_le_mul_of_nonneg_right hfactor hg
    nlinarith only [h]
  exact ⟨hb.2.trans hupper,hstart.trans (mul_le_mul_of_nonneg_left hb.1 hC2pos.le)⟩

/-- On every fixed compact set the actual pointed map eventually extends
to an actual smooth open partial diffeomorphism, with its genuine inverse. -/
 theorem sphereMap_eventually_partialDiffeomorph {p m : ℕ}
    {K : Set (Cartesian.Space p m)} (hK : IsCompact K) :
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S,
      ∃ e : PartialDiffeomorph 𝓘(ℝ,Cartesian.Space p m) (Compact.model p m)
          (Cartesian.Space p m) (Compact.Manifold p m) ∞,
        K ⊆ e.source ∧ (fun q => e q) = sphereMap p m S hS := by
  obtain ⟨U,hU,hKU,hInj⟩ := sphereMap_eventually_injective_neighbourhood hK
  filter_upwards [pullbackTensor_eventually_relative_bounds hK (by norm_num : (0 : ℝ) < 1/2),
    hInj] with S hbound hI
  intro hS
  apply exists_partialDiffeomorph_of_lower hS (by norm_num : (0 : ℝ) < 1/2) hK
    ((hI hS).mono hKU)
  intro q hq v
  simpa only [show (1-(1/2 : ℝ)) = (1/2 : ℝ) by norm_num] using (hbound q hq v).1

#print axioms pullbackTensor_eventually_relative_bounds
#print axioms pullbackTensor_eventually_norm_square_bounds
#print axioms sphereMap_eventually_partialDiffeomorph

end
end RicciVerification.Pointed
