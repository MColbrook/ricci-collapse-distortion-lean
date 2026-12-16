module

public import RicciVerification.RiemannianMetricMeasure
public import RicciVerification.ComparisonPoleBoundary
public import RicciVerification.CompactFiberDistances
public import RicciVerification.MetricVolumeHomothety
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Measure-level volume bound for the actual latitude-pole metric. The
open meridian chart is globally injective and omits exactly two null
singletons. Its true pullback metric is bounded by the product of an
interval of length pi*S and a round sphere with length factor sqrt S.
All coordinate, pullback, measure and scaling suppliers remain explicit. -/
@[expose] public section
open Bundle MeasureTheory TauCeti TauCeti.Manifold Set
open scoped ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1600000
namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.angularDimension

 def poleIntervalMetric (S : ℝ) :=
  ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
    (Compact.meridianInterval S)

 def poleUpperMetric (p : ℕ) (S : ℝ) (hS : 0<S) :=
  (poleIntervalMetric S).prodTangentSpace
    (MetricScaling.rescale (Cartesian.roundMetric p) ((Real.sqrt S)^2)
      (sq_pos_of_pos (Real.sqrt_pos.mpr hS)))

 theorem poleInterval_mass (S : ℝ) :
    Geometry.metricMeasure (poleIntervalMetric S) univ = ENNReal.ofReal (Real.pi*S) := by
  rw [poleIntervalMetric,Geometry.metricMeasure_restrictOpen]
  have hbase : Geometry.metricMeasure ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top) =
      (volume : Measure ℝ) := by
    rw [Geometry.metricMeasure_eq_base]
    have hb : (⟨((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).toRiemannianMetric⟩ :
        RiemannianBundle (TangentSpace 𝓘(ℝ,ℝ) : ℝ → Type _)) =
        inferInstanceAs (RiemannianBundle (TangentSpace 𝓘(ℝ,ℝ) : ℝ → Type _)) := by
      apply congrArg RiemannianBundle.mk
      rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofLE,
        TauCeti.toRiemannianMetric_riemannianMetricVectorSpace]
    have hv := TauCeti.riemannianVolume_eq_of_riemannianBundle_eq (I := 𝓘(ℝ,ℝ)) (M := ℝ)
      (⟨((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).toRiemannianMetric⟩) hb
      (Bundle.instIsContinuousRiemannianBundle ((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).toContinuousRiemannianMetric)
    rw [hv]
    exact TauCeti.riemannianVolume_eq_volume (E := ℝ)
  rw [hbase]
  have hi : MeasurableEmbedding (Subtype.val : Compact.meridianInterval S → ℝ) :=
    MeasurableEmbedding.subtypeVal (Compact.meridianInterval S).isOpen.measurableSet
  rw [hi.comap_apply]
  rw [image_univ]
  have hrange : Set.range (Subtype.val : Compact.meridianInterval S → ℝ) = Ioo (0 : ℝ) (Real.pi*S) := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [hrange,Real.volume_Ioo,sub_zero]

 theorem poleUpper_mass {S : ℝ} (hS : 0<S) (p : ℕ) :
    Geometry.metricMeasure (poleUpperMetric p S hS) univ =
      ENNReal.ofReal (Real.pi*S*((Real.sqrt S)^p)*Geometry.metricVolume (Cartesian.roundMetric p)) := by
  let g := MetricScaling.rescale (Cartesian.roundMetric p) ((Real.sqrt S)^2)
    (sq_pos_of_pos (Real.sqrt_pos.mpr hS))
  have hm : Geometry.metricMeasure g univ = ENNReal.ofReal (Geometry.metricVolume g) := by
    rw [Geometry.metricMeasure_apply g MeasurableSet.univ]
    simp only [preimage_univ]
    exact TauCeti.ofReal_riemannianTotalVolume.symm
  have hf : SFinite (Geometry.metricMeasure g) := by
    rw [Geometry.metricMeasure_eq_base]
    infer_instance
  letI := hf
  rw [poleUpperMetric,Geometry.metricMeasure_prod,← univ_prod_univ,Measure.prod_prod,
    poleInterval_mass,hm,Geometry.metricVolume_rescale_sq _ (Real.sqrt_pos.mpr hS)]
  simp only [finrank_euclideanSpace_fin]
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_pos Real.pi_pos hS).le
    (pow_nonneg (Real.sqrt_nonneg S) p)),ENNReal.ofReal_mul (mul_pos Real.pi_pos hS).le]
  rw [mul_assoc,ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg S) p)]

 theorem poleWarp_le_upper {S : ℝ} (hS : 0<S) (p : ℕ) (a : PolePolar S p)
    (v : TangentSpace (polePolarModel p) a) :
    (poleWarpMetric p S hS).inner a v v ≤ (poleUpperMetric p S hS).inner a v v := by
  have hprofile : (profile S a.1)^2≤S :=
    Compact.paperF_square_le_radius (Compact.meridianRadius_abs_le hS.le a.1)
  have hr : 0≤Cartesian.roundBilinearForm a.2 v.2 v.2 := by
    change 0 ≤ inner ℝ (Cartesian.sphereInclusionTangent a.2 v.2) (Cartesian.sphereInclusionTangent a.2 v.2)
    exact real_inner_self_nonneg
  rw [poleWarpMetric_inner,poleUpperMetric,ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [tangentSpaceProdEquiv_apply,MetricScaling.rescale_inner,Cartesian.roundMetric_inner,
    poleIntervalMetric,ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    ContMDiffRiemannianMetric.ofLE_inner,TauCeti.riemannianMetricVectorSpace_inner,
    tangentSpaceOpenEquiv_apply,Real.inner_apply,NormedSpace.fromTangentSpace_apply,Real.sq_sqrt hS.le]
  linarith [mul_le_mul_of_nonneg_right hprofile hr]

 theorem pole_image_mass {S : ℝ} (hS : 0<S) (p : ℕ) :
    Geometry.metricMeasure (poleMetric p S hS) (Set.range (@poleMap S p)) =
      Geometry.metricMeasure (poleWarpMetric p S hS) univ := by
  have h := Geometry.metricMeasure_image_pullback (poleMetric p S hS) (@poleMap S p)
    (poleMap_contMDiff S p) (poleMap_injective_mfderiv hS) MeasurableSet.univ
    (poleMap_injective hS).injOn (by simp [polePolarModel] <;> omega)
  rw [image_univ,poleMetric_pullback_eq] at h
  exact h

 theorem pole_omitted_mass_zero {S : ℝ} (hS : 0<S) (p : ℕ) :
    Geometry.metricMeasure (poleMetric p S hS) (Set.range (@poleMap S p))ᶜ=0 := by
  rw [poleMap_range_compl hS]
  exact measure_union_null (Geometry.metricMeasure_singleton _ (poleNorth p))
    (Geometry.metricMeasure_singleton _ (poleSouth p))

 theorem pole_total_mass_bound {S : ℝ} (hS : 0<S) (p : ℕ) :
    Geometry.metricMeasure (poleMetric p S hS) univ ≤
      ENNReal.ofReal (Real.pi*S*((Real.sqrt S)^p)*Geometry.metricVolume (Cartesian.roundMetric p)) := by
  have hfull := measure_eq_measure_of_null_sdiff
    (μ := Geometry.metricMeasure (poleMetric p S hS)) (Set.subset_univ (Set.range (@poleMap S p)))
    (by
      have he : (univ : Set (PoleSphere p)) \ Set.range (@poleMap S p) = (Set.range (@poleMap S p))ᶜ := by
        ext x
        constructor
        · intro hx
          exact hx.2
        · intro hx
          exact ⟨Set.mem_univ x,hx⟩
      rw [he]
      exact pole_omitted_mass_zero hS p)
  calc
    _ = Geometry.metricMeasure (poleMetric p S hS) (Set.range (@poleMap S p)) := hfull.symm
    _ = Geometry.metricMeasure (poleWarpMetric p S hS) univ := pole_image_mass hS p
    _ ≤ _ := ?_
  
  have h := Geometry.metricMeasure_le_of_inner_le (poleUpperMetric p S hS) (poleWarpMetric p S hS)
    MeasurableSet.univ (c := 1) zero_le_one (fun a _ v => by simpa only [one_pow,one_mul] using poleWarp_le_upper hS p a v)
  simpa only [preimage_univ,ENNReal.ofReal_one,one_pow,one_mul,poleUpper_mass hS p] using h

 theorem pole_volume_bound {S : ℝ} (hS : 0<S) (p : ℕ) :
    Geometry.metricVolume (poleMetric p S hS) ≤
      Real.pi*S*((Real.sqrt S)^p)*Geometry.metricVolume (Cartesian.roundMetric p) := by
  rw [Geometry.metricVolume_eq_metricMeasure,Measure.real]
  have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (pole_total_mass_bound hS p)
  have hn : 0≤Real.pi*S*((Real.sqrt S)^p)*Geometry.metricVolume (Cartesian.roundMetric p) :=
    mul_nonneg (mul_nonneg (mul_pos Real.pi_pos hS).le (pow_nonneg (Real.sqrt_nonneg S) p))
      (Geometry.metricVolume_nonneg _)
  rw [ENNReal.toReal_ofReal hn] at h
  exact h

end
end RicciVerification.Comparison

#print axioms RicciVerification.Comparison.poleIntervalMetric
#print axioms RicciVerification.Comparison.poleUpperMetric
#print axioms RicciVerification.Comparison.poleInterval_mass
#print axioms RicciVerification.Comparison.poleUpper_mass
#print axioms RicciVerification.Comparison.poleWarp_le_upper
#print axioms RicciVerification.Comparison.pole_image_mass
#print axioms RicciVerification.Comparison.pole_omitted_mass_zero
#print axioms RicciVerification.Comparison.pole_total_mass_bound
#print axioms RicciVerification.Comparison.pole_volume_bound
