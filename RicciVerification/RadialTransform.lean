module

public import RicciVerification.CartesianMetricMap
public import RicciVerification.ReducedMetric
public import RicciVerification.RadialClamp
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Actual radial transformations of the full radial--Heisenberg source.
A scalar radial expansion with speed at most one decreases the genuine
full tensor because the two group weights decrease with squared radius.
The smooth approximations prove that max(delta,abs r) decreases actual
ambient path distances. No truncated intrinsic distance is assumed. -/
@[expose] public section
open Filter
open scoped BigOperators ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 def radialTransform {m : ℕ} (T : ℝ → ℝ) (q : Reduced.Space m) : Reduced.Space m :=
    ((fun _ => T (Reduced.radial q)),q.2)

 def radialTransformDerivative (m : ℕ) (d : ℝ) : Reduced.Space m →L[ℝ] Reduced.Space m :=
    (ContinuousLinearMap.pi (fun _ : Fin (0+1) => d • Cartesian.du 0 m 0)).prod
      (ContinuousLinearMap.snd ℝ _ _)

 theorem radialTransformDerivative_apply {m : ℕ} (d : ℝ) (v : Reduced.Space m) :
    radialTransformDerivative m d v=((fun _ => d*Reduced.radial v),v.2) := rfl

 theorem radialTransform_hasFDerivAt {m : ℕ} {T : ℝ → ℝ} {d : ℝ} (q : Reduced.Space m)
    (hT : HasDerivAt T d (Reduced.radial q)) :
    HasFDerivAt (radialTransform T) (radialTransformDerivative m d) q := by
  have h := hT.comp_hasFDerivAt q (Cartesian.du 0 m 0).hasFDerivAt
  exact (hasFDerivAt_pi.mpr (fun _ : Fin (0+1) => h)).prodMk hasFDerivAt_snd

 theorem radialTransform_contDiff {m : ℕ} {n : ℕ∞ω} {T : ℝ → ℝ} (hT : ContDiff ℝ n T) :
    ContDiff ℝ n (@radialTransform m T) :=
    (contDiff_pi.mpr (fun _ : Fin (0+1) => hT.comp (Cartesian.du 0 m 0).contDiff)).prodMk contDiff_snd

 theorem radialTransform_metric_le {m : ℕ} (T : ℝ → ℝ) (q v : Reduced.Space m) {d : ℝ}
    (hd : |d|≤1) (hT : (Reduced.radial q)^2≤(T (Reduced.radial q))^2) :
    Cartesian.metricTensor (radialTransform T q)
      (radialTransformDerivative m d v) (radialTransformDerivative m d v)≤Cartesian.metricTensor q v v := by
  let r := T (Reduced.radial q)
  have hreg : Cartesian.radiusSquared q≤r^2 := by rw [Reduced.radiusSquared_eq];exact hT
  have hA := Cartesian.horizontalWeight_lower_on_region q r hreg
  have hB := Cartesian.centralWeight_lower_on_region q r hreg
  rw [Reduced.horizontalWeight_eq] at hA
  rw [Reduced.centralWeight_eq] at hB
  have hA2 := pow_le_pow_left₀ (paperA_pos r).le hA 2
  have hB2 := pow_le_pow_left₀ (paperB_pos r).le hB 2
  have hhor : 0≤(∑ i,(v.2.1 i)^2)+∑ i,(v.2.2.1 i)^2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hH := mul_le_mul_of_nonneg_right hA2 hhor
  have hC := mul_le_mul_of_nonneg_right hB2 (sq_nonneg (heisTheta q.2 v.2))
  have hd2 : d^2≤1 := by
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg d) zero_le_one).mpr hd
  have hR : (d*Reduced.radial v)^2≤(Reduced.radial v)^2 := by
    simpa only [mul_pow,one_mul] using mul_le_mul_of_nonneg_right hd2 (sq_nonneg (Reduced.radial v))
  rw [Reduced.metricTensor_apply,Reduced.metricTensor_apply,radialTransformDerivative_apply]
  change (d*Reduced.radial v)*(d*Reduced.radial v)+
    paperA r^2*((∑ i,v.2.1 i*v.2.1 i)+∑ i,v.2.2.1 i*v.2.2.1 i)+
    paperB r^2*(heisTheta q.2 v.2*heisTheta q.2 v.2)≤
      Reduced.radial v*Reduced.radial v+
        paperA (Reduced.radial q)^2*((∑ i,v.2.1 i*v.2.1 i)+∑ i,v.2.2.1 i*v.2.2.1 i)+
        paperB (Reduced.radial q)^2*(heisTheta q.2 v.2*heisTheta q.2 v.2)
  simp only [←pow_two]
  nlinarith only [hR,hH,hC]

 theorem radialTransform_dist_le {m : ℕ} {T : ℝ → ℝ} (hT : ContDiff ℝ 1 T)
    (hd : ∀ r,|deriv T r|≤1) (hge : ∀ r,|r|≤T r) (x y : Reduced.Space m) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
      (radialTransform T x) (radialTransform T y)≤
        @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist x y := by
  apply Geometry.cartesianMap_dist_le (radialTransform T) (radialTransform_contDiff hT) _ x y
  intro q v
  rw [(radialTransform_hasFDerivAt q ((hT.differentiable (by norm_num)) (Reduced.radial q)).hasDerivAt).fderiv]
  apply radialTransform_metric_le T q v (hd _)
  have hpos : 0≤T (Reduced.radial q) := (abs_nonneg _).trans (hge _)
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (Reduced.radial q)) hpos).mpr (hge _)

 def softRadialClamp {m : ℕ} (ε δ : ℝ) : Reduced.Space m → Reduced.Space m :=
    radialTransform (RadialSmoothing.clampRadius ε δ)

 theorem softRadialClamp_contDiff {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (@softRadialClamp m ε δ) :=
    radialTransform_contDiff (RadialSmoothing.clampRadius_contDiff hε hδ)

 theorem softRadialClamp_tensor_bound {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (q v : Reduced.Space m) :
    Cartesian.metricTensor (softRadialClamp ε δ q)
      (fderiv ℝ (softRadialClamp ε δ) q v) (fderiv ℝ (softRadialClamp ε δ) q v)≤
        Cartesian.metricTensor q v v := by
  unfold softRadialClamp
  rw [(radialTransform_hasFDerivAt q
    (RadialSmoothing.clampRadius_hasDerivAt hε hδ (Reduced.radial q))).fderiv]
  apply radialTransform_metric_le _ q v (RadialSmoothing.clampDerivative_abs_le_one hε hδ _)
  have hge := RadialSmoothing.clampRadius_ge_abs hε.le δ (Reduced.radial q)
  have hpos := (abs_nonneg (Reduced.radial q)).trans hge
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (Reduced.radial q)) hpos).mpr hge
 theorem softRadialClamp_dist_le {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (x y : Reduced.Space m) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
      (softRadialClamp ε δ x) (softRadialClamp ε δ y)≤
        @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist x y := by
  apply radialTransform_dist_le ((RadialSmoothing.clampRadius_contDiff hε hδ).of_le (by simp))
  · intro r
    rw [(RadialSmoothing.clampRadius_hasDerivAt hε hδ r).deriv]
    exact RadialSmoothing.clampDerivative_abs_le_one hε hδ r
  · exact RadialSmoothing.clampRadius_ge_abs hε.le δ

 def radialClamp {m : ℕ} (δ : ℝ) : Reduced.Space m → Reduced.Space m :=
    radialTransform (fun r => max δ |r|)

 theorem softRadialClamp_tendsto {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (q : Reduced.Space m) :
    Tendsto (fun ε : ℝ => softRadialClamp ε δ q) (𝓝 0) (𝓝 (radialClamp δ q)) := by
  unfold softRadialClamp radialClamp radialTransform
  exact (tendsto_pi_nhds.mpr (fun _ : Fin (0+1) =>
    RadialSmoothing.clampRadius_tendsto hδ (Reduced.radial q))).prodMk_nhds tendsto_const_nhds

/-- The actual singular-boundary truncation is globally distance decreasing. -/
 theorem radialClamp_dist_le {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (x y : Reduced.Space m) :
    @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist
      (radialClamp δ x) (radialClamp δ y)≤
        @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist x y := by
  letI : MetricSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace 0 m
  letI : PseudoMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
  letI : UniformSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toUniformSpace
  letI : Dist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toDist
  have ht := ((softRadialClamp_tendsto hδ.le x).mono_left nhdsWithin_le_nhds).dist
    ((softRadialClamp_tendsto hδ.le y).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds))
  apply le_of_tendsto ht
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0,0 < ε from self_mem_nhdsWithin] with ε hε
  exact softRadialClamp_dist_le hε hδ x y

 theorem radialClamp_fix {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (q : Reduced.Space m)
    (hq : δ≤Reduced.radial q) : radialClamp δ q=q := by
  apply Prod.ext
  · funext i
    change max δ |Reduced.radial q|=q.1 i
    rw [abs_of_nonneg (hδ.le.trans hq),max_eq_right hq]
    have hi : i=(0 : Fin (0+1)) := by apply Fin.ext;omega
    simp only [Reduced.radial,hi]
  · rfl

#print axioms radialTransform_hasFDerivAt
#print axioms radialTransform_metric_le
#print axioms radialTransform_dist_le
#print axioms softRadialClamp_contDiff
#print axioms softRadialClamp_tensor_bound
#print axioms softRadialClamp_dist_le
#print axioms radialClamp_dist_le
#print axioms radialClamp_fix

end
end RicciVerification.Blowdown