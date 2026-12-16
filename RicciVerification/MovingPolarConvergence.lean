module

public import RicciVerification.MovingPolarNative
public import RicciVerification.MovingBlowdownNativeBounds
public import RicciVerification.MovingBlowdownSphereCoefficients

/-! Uniform actual moving polar native norm comparison on every compact
model set in the finite positive sphere regime. Physical radius positivity
is derived from r_i/R_i escaping and genuine compact coordinate bounds.
All coefficient thresholds precede points and native tangent vectors. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section
local instance polarConvergenceSphereDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p)=p+1) := ⟨by simp [Cartesian.AngularAmbient]⟩

 theorem movingPolar_positive_of_radial_bound {p m : ℕ} {r R B : ℝ} (hR : 0<R)
    (q : SphereProductSpace p m) (hcenter : (B+1)*R≤r)
    (hq : |Reduced.radial ((flatCoordinates m).symm q.1)|≤B) :
    0<Reduced.radial (movingSphereBase m r R q.1) := by
  have hl := (abs_le.mp hq).1
  have hh : 0≤R*(Reduced.radial ((flatCoordinates m).symm q.1)+B) := mul_nonneg hR.le (by linarith)
  rw [movingSphereBase,movingChart_radial]
  nlinarith only [hh,hcenter,hR]

 theorem movingPolar_eventually_positive_on_compact {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ}
    (hescape : Tendsto (fun i => r i/scale i) l atTop)
    {K : Set (SphereProductSpace p m)} (hK : IsCompact K) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀q∈K,0<Reduced.radial (movingSphereBase m (r i) (scale i) q.1) := by
  have hc : Continuous (fun q : SphereProductSpace p m =>
      |Reduced.radial ((flatCoordinates m).symm q.1)|) :=
    (((Cartesian.du 0 m 0).continuous.comp (flatCoordinates m).symm.continuous).comp continuous_fst).abs
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc.continuousOn
  filter_upwards [hescape.eventually (eventually_ge_atTop (B+1))] with i hi hR q hq
  exact movingPolar_positive_of_radial_bound hR q ((le_div_iff₀ hR).mp hi) (hB ⟨q,hq,rfl⟩)

 theorem movingPolarEnergy_eventually_factor_on_compact {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} {σ C : ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0)
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 σ)) (hσ : 0<σ) (hC : 1<C)
    {K : Set (SphereProductSpace p m)} (hK : IsCompact K) :
    ∀ᶠ i in l,∀hR : 0<scale i,∀q∈K,∀v : TangentSpace (sphereProductModel p m) q,
      movingPolarEnergy (r i) (scale i) q v v≤C ^ 2*(sphereProductMetric p m σ hσ).inner q v v ∧
      (sphereProductMetric p m σ hσ).inner q v v≤C ^ 2*movingPolarEnergy (r i) (scale i) q v v := by
  let KB : Set (Reduced.Space m) := (fun q : SphereProductSpace p m => (flatCoordinates m).symm q.1)''K
  have hKB : IsCompact KB := hK.image ((flatCoordinates m).symm.continuous.comp continuous_fst)
  let KR : Set ℝ := (@Reduced.radial m)''KB
  have hKR : IsCompact KR := hKB.image (Cartesian.du 0 m 0).continuous
  have hb := movingMetrics_eventually_factor_on_compact hr hrel hscale hKB hC
  have hs := movingSphereRatio_eventually_factor hr hrel hf hσ hC hKR
  filter_upwards [hb,hs] with i hi hsi hR q hq v
  have hqB : (flatCoordinates m).symm q.1∈KB := ⟨q,hq,rfl⟩
  have hqR : Reduced.radial ((flatCoordinates m).symm q.1)∈KR := ⟨_,hqB,rfl⟩
  have hbase (u : Reduced.Space m) :
      movingTensor m (r i) (scale i) ((flatCoordinates m).symm q.1) u u≤C ^ 2*flatTensor m u u ∧
      flatTensor m u u≤C ^ 2*movingTensor m (r i) (scale i) ((flatCoordinates m).symm q.1) u u := by
    have hh := hi hR _ hqB ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((flatCoordinates m).symm q.1)).symm u)
    rw [movingMetric_inner hR,flatRiemannianMetric_inner] at hh
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hh
  have hsphere : (paperF (Reduced.radial (movingSphereBase m (r i) (scale i) q.1))/scale i)^2≤C ^ 2*σ^2 ∧
      σ^2≤C ^ 2*(paperF (Reduced.radial (movingSphereBase m (r i) (scale i) q.1))/scale i)^2 := by
    simpa only [movingSphereBase,movingChart_radial] using hsi _ hqR
  exact movingPolarEnergy_factor_of_base_sphere hσ q hbase hsphere v

 theorem movingPolarMaps_eventually_native_bounds_on_compact {ι : Type*} {l : Filter ι}
    {r scale : ι → ℝ} {p m : ℕ} {σ C : ℝ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    (hf : Tendsto (fun i => paperF (r i)/scale i) l (𝓝 σ)) (hσ : 0<σ) (hC : 1<C)
    {K : Set (SphereProductSpace p m)} (hK : IsCompact K) :
    ∀ᶠ i in l,∀hR : 0<scale i,
      letI := sphereProductRiemannianBundle p m σ hσ
      letI := fullRescaledRiemannianBundle p m hR
      ∀q∈K,∀v : TangentSpace (sphereProductModel p m) q,
        ‖mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m (r i) (scale i)) q v‖≤C*‖v‖ ∧
        ‖v‖≤C*‖mfderiv (sphereProductModel p m) 𝓘(ℝ,Cartesian.Space p m) (movingPolarMap p m (r i) (scale i)) q v‖ := by
  obtain ⟨hr,hrel⟩ := escaping_radius_parameters hscale hescape
  have hne := (hscale.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ h => h.ne'
  filter_upwards [movingPolarEnergy_eventually_factor_on_compact hr hrel hne hf hσ hC hK,
    movingPolar_eventually_positive_on_compact hescape hK] with i hi hpos hR
  intro q hq v
  exact movingPolarMap_native_norm_bounds hR hσ (by linarith) q (hpos hR q hq) (hi hR q hq) v

#print axioms movingPolar_positive_of_radial_bound
#print axioms movingPolar_eventually_positive_on_compact
#print axioms movingPolarEnergy_eventually_factor_on_compact
#print axioms movingPolarMaps_eventually_native_bounds_on_compact
end
end RicciVerification.Blowdown