module

public import RicciVerification.BlowdownBallConfinement
public import RicciVerification.BlowdownTruncatedMetric
public import RicciVerification.BlowdownLimitTruncation

/-! Uniform comparison of the two genuine truncated smooth metrics on a
fixed compact coordinate region. Positivity is supplied by the actual
metric; no native norm or ambient distance comparison is assumed. -/
@[expose] public section
open Bundle Manifold Filter
open scoped Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def positiveNormRegion (m : ℕ) (δ B : ℝ) : Set (Reduced.Space m) :=
    {q | ‖q‖≤B}∩{q | δ≤Reduced.radial q}

 theorem positiveNormRegion_isCompact (m : ℕ) (δ B : ℝ) : IsCompact (positiveNormRegion m δ B) :=
    (Cartesian.euclidean_norm_sublevel_isCompact (p := 0) (m := m) B).inter_right
      (isClosed_le continuous_const (Cartesian.du 0 m 0).continuous)

 theorem positiveNormRegion_eventually_relative_bounds (m : ℕ) {δ B ε : ℝ}
    (hδ : 0<δ) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀q∈positiveNormRegion m δ B,∀v : Reduced.Space m,
      (1-ε)*limitTensor m q v v≤rescaledTensor m R q v v ∧
        rescaledTensor m R q v v≤(1+ε)*limitTensor m q v v :=
    rescaledTensor_eventually_relative_bounds (positiveNormRegion_isCompact m δ B)
      (fun q hq => hδ.trans_le hq.2) hε

 theorem relative_inner_bounds_to_factor {A B C : ℝ} (hA : 0≤A) (hC : 1<C)
    (hl : (1-(1-(C ^ 2)⁻¹))*A≤B) (hu : B≤(1+(1-(C ^ 2)⁻¹))*A) :
    B≤C ^ 2*A ∧ A≤C ^ 2*B := by
  have hC0 : 0<C := by linarith
  have hC2 : 0<C ^ 2 := sq_pos_of_pos hC0
  have he : 1-(1-(C ^ 2)⁻¹)=(C ^ 2)⁻¹ := by ring
  rw [he] at hl
  refine ⟨hu.trans (mul_le_mul_of_nonneg_right ?_ hA),(inv_mul_le_iff₀ hC2).mp hl⟩
  apply (mul_le_mul_iff_right₀ hC2).mp
  calc
    C ^ 2*(1+(1-(C ^ 2)⁻¹))=2*C ^ 2-1 := by
      rw [mul_add,mul_sub,mul_one,mul_inv_cancel₀ hC2.ne']
      ring
    _≤C ^ 2*C ^ 2 := by nlinarith [sq_nonneg (C ^ 2-1)]

 theorem truncatedMetrics_eventually_factor_on_box (m : ℕ) {δ B C : ℝ}
    (hδ : 0<δ) (hC : 1<C) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀a : TruncatedBase δ m,‖a.val‖≤B →
      ∀v : TangentSpace 𝓘(ℝ,Reduced.Space m) a,
        (truncatedRescaledMetric δ m hR).inner a v v≤C ^ 2*(truncatedLimitMetric δ m hδ).inner a v v ∧
          (truncatedLimitMetric δ m hδ).inner a v v≤C ^ 2*(truncatedRescaledMetric δ m hR).inner a v v := by
  have hC0 : 0<C := by linarith
  have hC2 : 0<C ^ 2 := sq_pos_of_pos hC0
  have hC21 : 1<C ^ 2 := by nlinarith
  have he : 0<1-(C ^ 2)⁻¹ := by
    have hi : (C ^ 2)⁻¹<1 := by
      rw [←one_div]
      apply (div_lt_iff₀ hC2).mpr
      simpa only [one_mul] using hC21
    linarith
  have ht := positiveNormRegion_eventually_relative_bounds (m := m) (B := B) hδ he
  filter_upwards [ht] with R ht hR a hbox v
  have har : δ<Reduced.radial a.val := a.property
  have hv := ht a.val ⟨hbox,har.le⟩
    (NormedSpace.fromTangentSpace a.val (TauCeti.Manifold.tangentSpaceOpenEquiv a v))
  have hRinner : (truncatedRescaledMetric δ m hR).inner a v v=
      rescaledTensor m R a.val
        (NormedSpace.fromTangentSpace a.val (TauCeti.Manifold.tangentSpaceOpenEquiv a v))
        (NormedSpace.fromTangentSpace a.val (TauCeti.Manifold.tangentSpaceOpenEquiv a v)) := by
    simpa only [NormedSpace.fromTangentSpace_apply] using truncatedRescaledMetric_inner hR a v v
  rw [←truncatedLimitMetric_inner hδ a v v,←hRinner] at hv
  apply relative_inner_bounds_to_factor ?_ hC hv.1 hv.2
  by_cases hv0 : v=0
  · subst v
    simp
  · exact ((truncatedLimitMetric δ m hδ).pos a v hv0).le

#print axioms positiveNormRegion_isCompact
#print axioms positiveNormRegion_eventually_relative_bounds
#print axioms relative_inner_bounds_to_factor
#print axioms truncatedMetrics_eventually_factor_on_box

end
end RicciVerification.Blowdown
