module

public import RicciVerification.InfiniteMovingTensorLimit
public import RicciVerification.InfiniteMovingNative

/-! Native differential bounds for the actual infinite-sphere source
maps. Compact convergence is converted to all-vector factors; the proved
source-energy identity identifies those factors with actual tangent
norms. Thresholds precede every controlled point and vector. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

 theorem infiniteMovingTensor_eventually_relative_bounds {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (p m : ℕ) (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hSphere : Tendsto (fun i => paperF (r i)/scale i) l atTop)
    (hscale : ∀ᶠ i in l,scale i≠0) {K : Set (InfiniteFlatSpace p m)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in l,∀q∈K,∀v : InfiniteFlatSpace p m,
      (1-ε)* inner ℝ v v≤ infiniteMovingTensor p m (r i) (scale i) q v v ∧
      infiniteMovingTensor p m (r i) (scale i) q v v≤(1+ε)* inner ℝ v v :=
    Geometry.compact_tensor_bounds_of_tendstoUniformlyOn hK (fun _ => innerSL ℝ)
      continuousOn_const (fun _ _ v hv => real_inner_self_pos.mpr hv)
      (fun i q => infiniteMovingTensor p m (r i) (scale i) q)
      (infiniteMovingTensor_tendstoUniformlyOn p m hr hrel hSphere hscale hK) hε

 theorem infiniteMovingTensor_eventually_factor_on_compact {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (p m : ℕ) (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hSphere : Tendsto (fun i => paperF (r i)/scale i) l atTop)
    (hscale : ∀ᶠ i in l,scale i≠0) {K : Set (InfiniteFlatSpace p m)} (hK : IsCompact K)
    {C : ℝ} (hC : 1<C) :
    ∀ᶠ i in l,∀q∈K,∀v : InfiniteFlatSpace p m,
      infiniteMovingTensor p m (r i) (scale i) q v v≤C ^ 2* inner ℝ v v ∧
      inner ℝ v v≤C ^ 2* infiniteMovingTensor p m (r i) (scale i) q v v := by
  have hC0 : 0<C := by linarith
  have hC2 : 0<C ^ 2 := sq_pos_of_pos hC0
  have hC21 : 1<C ^ 2 := by nlinarith
  have hε : 0<1-(C ^ 2)⁻¹ := by
    have hi : (C ^ 2)⁻¹<1 := by
      rw [←one_div]
      apply (div_lt_iff₀ hC2).mpr
      simpa only [one_mul] using hC21
    linarith
  filter_upwards [infiniteMovingTensor_eventually_relative_bounds p m hr hrel hSphere hscale hK hε]
    with i hi q hq v
  have hb := hi q hq v
  exact relative_inner_bounds_to_factor real_inner_self_nonneg hC hb.1 hb.2

 theorem infiniteMovingMap_native_norm_bounds {p m : ℕ} {r R C : ℝ}
    (hr : 0<r) (hR : 0<R) (hC : 0≤C) (q : InfiniteFlatSpace p m)
    (hq : 0<Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))
    (hbound : ∀u : InfiniteFlatSpace p m,
      infiniteMovingTensor p m r R q u u≤C ^ 2* inner ℝ u u ∧
      inner ℝ u u≤C ^ 2* infiniteMovingTensor p m r R q u u) :
    letI := fullRescaledRiemannianBundle p m hR
    ∀v : TangentSpace 𝓘(ℝ,InfiniteFlatSpace p m) q,
      ‖mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) (infiniteMovingMap p m r R) q v‖≤C*‖v‖ ∧
      ‖v‖≤C*‖mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) (infiniteMovingMap p m r R) q v‖ := by
  letI := fullRescaledRiemannianBundle p m hR
  intro v
  have hs : inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v)=‖v‖^2 := real_inner_self_eq_norm_sq v
  have ht : infiniteMovingTensor p m r R q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v)=
      ‖mfderiv 𝓘(ℝ,InfiniteFlatSpace p m) 𝓘(ℝ,Cartesian.Space p m) (infiniteMovingMap p m r R) q v‖^2 := by
    rw [←infiniteMovingMap_rescaled_inner hr hR q hq]
    exact real_inner_self_eq_norm_sq (mfderiv 𝓘(ℝ,InfiniteFlatSpace p m)
      𝓘(ℝ,Cartesian.Space p m) (infiniteMovingMap p m r R) q v)
  have hb := hbound (NormedSpace.fromTangentSpace (𝕜 := ℝ) q v)
  rw [hs,ht] at hb
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    simpa only [mul_pow] using hb.1
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    simpa only [mul_pow] using hb.2

 theorem infiniteMoving_eventually_positive_on_compact {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (p m : ℕ) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    {K : Set (InfiniteFlatSpace p m)} (hK : IsCompact K) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀q∈K,
      0<Reduced.radial (movingSphereBase m (r i) (scale i) (infiniteBaseCoordinates p m q)) := by
  let f : InfiniteFlatSpace p m → SphereProductSpace p m :=
    fun q => (infiniteBaseCoordinates p m q,axisDirection p)
  have hF : Continuous f := (infiniteBaseCoordinates p m).continuous.prodMk continuous_const
  filter_upwards [movingPolar_eventually_positive_on_compact (p := p) (m := m) hescape (hK.image hF)]
    with i hi hR q hq
  exact hi hR (f q) ⟨q,hq,rfl⟩

#print axioms infiniteMovingTensor_eventually_relative_bounds
#print axioms infiniteMovingTensor_eventually_factor_on_compact
#print axioms infiniteMovingMap_native_norm_bounds
#print axioms infiniteMoving_eventually_positive_on_compact
end
end RicciVerification.Blowdown
