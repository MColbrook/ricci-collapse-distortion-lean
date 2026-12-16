module

public import RicciVerification.SourceCommonAmbient
public import RicciVerification.BlowdownMetricRegimes

/-! Source Proposition 6.1, whole original sequences under the stated
ratio limits, and occurrence of all three escaping regimes. Convergence
uses the explicitly defined all-radius/all-error common-ambient criterion
with radius slack. These are proved conversions of actual source metric
approximations, not assumptions about the geometric limits. -/
@[expose] public section
open Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace RicciVerification.Blowdown
noncomputable section

 theorem full_finite_ratio_common_ambient {p m : ℕ} (hp : p≠0)
    (R : ℕ → ℝ) (hR : ∀i,0<R i) (hRtop : Tendsto R atTop atTop)
    (q : ℕ → Cartesian.Space p m) {u : ℝ}
    (hu : Tendsto (fun i => Real.sqrt (Cartesian.radiusSquared (q i))/R i) atTop (𝓝 u)) :
    FullSourceSequenceCommonAmbient p m R hR q (limitMetric m) (pointAtHeight m u) := by
  exact (full_source_sequence_common_ambient_iff p m R hR q (limitMetric m)
    (pointAtHeight m u)).mp (full_moving_finite_approximations hp R hR hRtop q hu)

 theorem full_collapsed_ratio_common_ambient {p m : ℕ} (hp : p≠0)
    (R : ℕ → ℝ) (hR : ∀i,0<R i) (hRtop : Tendsto R atTop atTop)
    (q : ℕ → Cartesian.Space p m)
    (hescape : Tendsto (fun i => Real.sqrt (Cartesian.radiusSquared (q i))/R i) atTop atTop)
    (hzero : Tendsto (fun i => paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/R i) atTop (𝓝 0)) :
    FullSourceSequenceCommonAmbient p m R hR q (inferInstance : MetricSpace (FlatSpace m)) 0 := by
  apply (full_source_sequence_common_ambient_iff p m R hR q
    (inferInstance : MetricSpace (FlatSpace m)) 0).mp
  intro T hT ε hε
  filter_upwards [arbitrary_escaping_collapsed_pointed_approximations hp q
    hRtop hescape hzero hT hε] with i hi
  exact ⟨_,hi (hR i)⟩

 theorem full_finite_sphere_ratio_common_ambient {p m : ℕ} (hp : p≠0)
    (R : ℕ → ℝ) (hR : ∀i,0<R i) (hRtop : Tendsto R atTop atTop)
    (q : ℕ → Cartesian.Space p m) {σ : ℝ} (hσ : 0<σ)
    (hescape : Tendsto (fun i => Real.sqrt (Cartesian.radiusSquared (q i))/R i) atTop atTop)
    (hfinite : Tendsto (fun i => paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/R i) atTop (𝓝 σ)) :
    FullSourceSequenceCommonAmbient p m R hR q
      (sphereProductPathMetric hp m σ hσ) (sphereProductBasepoint p m) := by
  apply (full_source_sequence_common_ambient_iff p m R hR q
    (sphereProductPathMetric hp m σ hσ) (sphereProductBasepoint p m)).mp
  intro T hT ε hε
  filter_upwards [arbitrary_escaping_finite_sphere_pointed_approximations hp q
    hRtop hescape hfinite hσ hT hε] with i hi
  exact hi (hR i)

 theorem full_infinite_sphere_ratio_common_ambient {p m : ℕ}
    (R : ℕ → ℝ) (hR : ∀i,0<R i) (hRtop : Tendsto R atTop atTop)
    (q : ℕ → Cartesian.Space p m)
    (hescape : Tendsto (fun i => Real.sqrt (Cartesian.radiusSquared (q i))/R i) atTop atTop)
    (hinfinite : Tendsto (fun i => paperF (Real.sqrt (Cartesian.radiusSquared (q i)))/R i) atTop atTop) :
    FullSourceSequenceCommonAmbient p m R hR q
      (inferInstance : MetricSpace (InfiniteFlatSpace p m)) 0 := by
  apply (full_source_sequence_common_ambient_iff p m R hR q
    (inferInstance : MetricSpace (InfiniteFlatSpace p m)) 0).mp
  intro T hT ε hε
  filter_upwards [arbitrary_escaping_infinite_sphere_pointed_approximations q
    hRtop hescape hinfinite hT hε] with i hi
  exact hi (hR i)

 theorem three_sphere_common_ambient_regimes {p m : ℕ} (hp : p≠0) (σ : ℝ) (hσ : 0<σ)
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    (∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      Geometry.IsPointedCommonAmbientApproximation (fullRescaledMetricSpace p m hR)
        (inferInstance : MetricSpace (FlatSpace m))
        (movingFullBasepoint p m (R^((3 : ℝ)/2))) 0 T ε) ∧
    (∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      Geometry.IsPointedCommonAmbientApproximation (fullRescaledMetricSpace p m hR)
        (sphereProductPathMetric hp m σ hσ)
        (movingFullBasepoint p m (σ^2*R^2)) (sphereProductBasepoint p m) T ε) ∧
    (∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      Geometry.IsPointedCommonAmbientApproximation (fullRescaledMetricSpace p m hR)
        (inferInstance : MetricSpace (InfiniteFlatSpace p m))
        (movingFullBasepoint p m (R^3)) 0 T ε) := by
  have hη : 0<ε/4 := by linarith only [hε]
  obtain ⟨h0,hs,hInf⟩ := three_sphere_metric_regimes hp σ hσ
    (show 0<T+ε by linarith only [hT,hε]) hη
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h0] with R hi hR
    obtain ⟨f,hf⟩ := hi hR
    exact Geometry.commonAmbient_of_pointedApproximation (fullRescaledMetricSpace p m hR)
      (inferInstance : MetricSpace (FlatSpace m)) _ _ f hT hε hη
      (by linarith only [hε]) hf
  · filter_upwards [hs] with R hi hR
    obtain ⟨f,hf⟩ := hi hR
    exact Geometry.commonAmbient_of_pointedApproximation (fullRescaledMetricSpace p m hR)
      (sphereProductPathMetric hp m σ hσ) _ _ f hT hε hη
      (by linarith only [hε]) hf
  · filter_upwards [hInf] with R hi hR
    obtain ⟨f,hf⟩ := hi hR
    exact Geometry.commonAmbient_of_pointedApproximation (fullRescaledMetricSpace p m hR)
      (inferInstance : MetricSpace (InfiniteFlatSpace p m)) _ _ f hT hε hη
      (by linarith only [hε]) hf

end
end RicciVerification.Blowdown

#print axioms RicciVerification.Blowdown.full_finite_ratio_common_ambient
#print axioms RicciVerification.Blowdown.full_collapsed_ratio_common_ambient
#print axioms RicciVerification.Blowdown.full_finite_sphere_ratio_common_ambient
#print axioms RicciVerification.Blowdown.full_infinite_sphere_ratio_common_ambient
#print axioms RicciVerification.Blowdown.three_sphere_common_ambient_regimes
