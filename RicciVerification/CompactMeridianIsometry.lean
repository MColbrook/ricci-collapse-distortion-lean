module

public import RicciVerification.CompactMeridianLipschitz

/-! A genuine unit-speed meridian and its isometric interval restriction
for the actual compact Riemannian path metric. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

 def meridianParameter {p m : ℕ} (z : HopfSphere m) (s : ℝ) : MeridianDomain p m :=
  ((s, z), unitDirection p)

 theorem meridianParameter_contMDiff {p m : ℕ} (z : HopfSphere m) :
    ContMDiff 𝓘(ℝ, ℝ) (meridianModel p m) ∞ (@meridianParameter p m z) :=
  (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const

 theorem meridianParameter_mfderiv {p m : ℕ} (z : HopfSphere m) (s : ℝ)
    (t : TangentSpace 𝓘(ℝ, ℝ) s) :
    mfderiv 𝓘(ℝ, ℝ) (meridianModel p m) (meridianParameter (p := p) z) s t = ((NormedSpace.fromTangentSpace s t, 0), 0) := by
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (meridianBaseModel m)
      (fun r : ℝ => (r, z)) s := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h₂ := h₁.mfderiv_prodMk_apply
    (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 p) (c := unitDirection p)) t
  have h₃ := (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := s)).mfderiv_prodMk_apply
    (mdifferentiableAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 (2 * m + 1)) (c := z)) t
  calc
    _ = (mfderiv 𝓘(ℝ, ℝ) (meridianBaseModel m) (fun r : ℝ => (r, z)) s t,
        mfderiv 𝓘(ℝ, ℝ) (𝓡 p) (fun _ : ℝ => unitDirection p) s t) := h₂
    _ = _ := by
      apply Prod.ext
      · convert! h₃ using 1 <;> simp [mfderiv_id, mfderiv_const, NormedSpace.fromTangentSpace_apply]
      · rw [mfderiv_const]
        rfl
 def meridianCurve {p m : ℕ} (S : ℝ) (z : HopfSphere m) (s : ℝ) : Manifold p m :=
  meridianSphereMap S (meridianParameter (p := p) z s)

 theorem meridianCurve_contMDiff {p m : ℕ} (S : ℝ) (z : HopfSphere m) :
    ContMDiff 𝓘(ℝ, ℝ) (model p m) ∞ (@meridianCurve p m S z) :=
  (meridianSphereMap_contMDiff p m S).comp (meridianParameter_contMDiff z)

 theorem meridianCurve_mfderiv {p m : ℕ} (S : ℝ) (z : HopfSphere m) (s : ℝ)
    (t : TangentSpace 𝓘(ℝ, ℝ) s) :
    mfderiv 𝓘(ℝ, ℝ) (model p m) (meridianCurve (p := p) S z) s t =
      mfderiv (meridianModel p m) (model p m) (meridianSphereMap S)
        (meridianParameter (p := p) z s) ((NormedSpace.fromTangentSpace s t, 0), 0) := by
  have hc := mfderiv_comp_apply s
    ((meridianSphereMap_contMDiff p m S).mdifferentiableAt (x := meridianParameter (p := p) z s) (by simp))
    ((meridianParameter_contMDiff z).mdifferentiableAt (x := s) (by simp)) t
  rw [meridianParameter_mfderiv] at hc
  exact hc

 theorem meridianCurve_metric {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (z : HopfSphere m) (s : ℝ) (t : TangentSpace 𝓘(ℝ, ℝ) s) :
    (riemannianMetric p m S hS).inner (meridianCurve (p := p) S z s)
      (mfderiv 𝓘(ℝ, ℝ) (model p m) (meridianCurve (p := p) S z) s t)
      (mfderiv 𝓘(ℝ, ℝ) (model p m) (meridianCurve (p := p) S z) s t) = (NormedSpace.fromTangentSpace s t) ^ 2 := by
  rw [meridianCurve_mfderiv]
  have h := riemannianMetric_meridian_pullback hS (meridianParameter (p := p) z s)
    ((NormedSpace.fromTangentSpace s t, 0), 0) ((NormedSpace.fromTangentSpace s t, 0), 0)
  simpa [meridianCurve, meridianParameter, Cartesian.roundBilinearForm, hopfHorizontalForm, hopfOneForm, hopfInclusionTangent, map_zero, zero_mul, mul_zero,
    zero_add, add_zero, pow_two] using h

 theorem meridianCurve_lipschitz {p m : ℕ} {S : ℝ} (hS : 0 < S) (z : HopfSphere m) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    LipschitzWith 1 (@meridianCurve p m S z) := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hS
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  letI : IsRiemannianManifold (model p m) (Manifold p m) := pathMetricSpace_isRiemannian p m S hS
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    ((meridianCurve_contMDiff S z).of_le (by simp)) one_ne_zero
  intro s t
  simp only [NNReal.coe_one, one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [(riemannianMetric p m S hS).norm_sq, meridianCurve_metric hS,
    norm_tangentSpace_vectorSpace]
  simp only [NormedSpace.fromTangentSpace_apply, Real.norm_eq_abs, sq_abs]
  exact le_rfl

 theorem meridianProjection_curve {p m : ℕ} {S : ℝ} (hS : 0 < S) (z : HopfSphere m)
    {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.pi * S)) :
    meridianProjection S (@meridianCurve p m S z s) = s := by
  have hθ : θ S s ∈ Set.Icc 0 Real.pi := by
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hS.le) hs.1
    · dsimp [θ]
      calc
        S⁻¹ * s ≤ S⁻¹ * (Real.pi * S) := mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hS.le)
        _ = Real.pi := by field_simp
  change S * Real.arccos (Real.cos (θ S s)) = s
  rw [Real.arccos_cos hθ.1 hθ.2]
  dsimp [θ]
  field_simp

 theorem meridianCurve_isometry {p m : ℕ} {S : ℝ} (hS : 0 < S) (z : HopfSphere m) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    Isometry (fun s : Set.Icc (0 : ℝ) (Real.pi * S) => @meridianCurve p m S z s) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  apply Isometry.of_dist_eq
  intro s t
  apply le_antisymm
  · simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using
      (meridianCurve_lipschitz (p := p) hS z).dist_le_mul (s : ℝ) (t : ℝ)
  · have h := (meridianProjection_lipschitz (p := p) (m := m) hS).dist_le_mul
      (meridianCurve (p := p) S z s) (meridianCurve (p := p) S z t)
    simpa only [meridianProjection_curve hS z s.property,
      meridianProjection_curve hS z t.property, NNReal.coe_one, one_mul, Subtype.dist_eq] using h

#print axioms meridianCurve_mfderiv
#print axioms meridianCurve_metric
#print axioms meridianCurve_lipschitz
#print axioms meridianCurve_isometry

end
end RicciVerification.Compact