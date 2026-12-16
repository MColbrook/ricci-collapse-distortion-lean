module

public import RicciVerification.EuclideanDimensionModels
public import RicciVerification.CommonAmbientSourceTransport
public import RicciVerification.BlowdownAllProperLimits

/-! The actual Euclidean pullback models retain every proper moving
common-ambient blowdown limit and the whole real-scale fixed-pole limit.
Distances are literally the actual transported path distance divided by
R. The same absolute embedding constant precedes all dimensions, scales,
marks and limits. This uses the proved marked proper-limit uniqueness
and actual model embeddings, rather than assuming an identification.
No separate equivalence with an external pointed-GH library is asserted. -/
@[expose] public section
open Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
universe u
namespace RicciVerification.EuclideanRealization
noncomputable section

 @[instance_reducible] def rescaledMetricSpace (p m : ℕ) {R : ℝ} (hR : 0<R) :
    MetricSpace (Space p m) := Geometry.dividedMetric (metricSpace p m) R hR

 theorem rescaledMetricSpace_dist {p m : ℕ} {R : ℝ} (hR : 0<R) (x y : Space p m) :
    @dist (Space p m) (rescaledMetricSpace p m hR).toDist x y=
      @dist (Space p m) (metricSpace p m).toDist x y/R := rfl

 theorem rescaled_coordinates_dist {p m : ℕ} {R : ℝ} (hR : 0<R) (x y : Space p m) :
    @dist (Cartesian.Space p m) (Blowdown.fullRescaledMetricSpace p m hR).toDist
      (diffeomorph p m x) (diffeomorph p m y)=
        @dist (Space p m) (rescaledMetricSpace p m hR).toDist x y := by
  rw [Blowdown.fullRescaledMetricSpace_dist,rescaledMetricSpace_dist,metricSpace_dist_eq]

 def SequenceCommonAmbient {Y : Type*} (p m : ℕ) (R : ℕ → ℝ) (hR : ∀i,0<R i)
    (q : ℕ → Space p m) (dY : MetricSpace Y) (y0 : Y) : Prop :=
    ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∀ᶠ i : ℕ in atTop,
      Geometry.IsPointedCommonAmbientApproximation (rescaledMetricSpace p m (hR i)) dY (q i) y0 T ε

 theorem sequence_common_ambient_iff {Y : Type*} (p m : ℕ) (R : ℕ → ℝ) (hR : ∀i,0<R i)
    (q : ℕ → Space p m) (dY : MetricSpace Y) (y0 : Y) :
    SequenceCommonAmbient p m R hR q dY y0 ↔
      Blowdown.FullSourceSequenceCommonAmbient p m R hR ((diffeomorph p m) ∘ q) dY y0 := by
  constructor
  · intro h T hT ε hε
    filter_upwards [h T hT ε hε] with i hi
    exact (Geometry.commonAmbient_transport_source_iff
      (Blowdown.fullRescaledMetricSpace p m (hR i)) (rescaledMetricSpace p m (hR i)) dY
      (diffeomorph p m).toEquiv (rescaled_coordinates_dist (hR i)) (q i) y0 T ε).mp hi
  · intro h T hT ε hε
    filter_upwards [h T hT ε hε] with i hi
    exact (Geometry.commonAmbient_transport_source_iff
      (Blowdown.fullRescaledMetricSpace p m (hR i)) (rescaledMetricSpace p m (hR i)) dY
      (diffeomorph p m).toEquiv (rescaled_coordinates_dist (hR i)) (q i) y0 T ε).mpr hi

 theorem all_proper_limits_absolute_euclidean_embedding :
    ∃C : ℝ,1≤C ∧ ∀(p m : ℕ)(hp : p≠0)(R : ℕ → ℝ)(hR : ∀i,0<R i)
      (hRtop : Tendsto R atTop atTop) (q : ℕ → Space p m)
      (Y : Type u) [MetricSpace Y] [ProperSpace Y] (y0 : Y),
      SequenceCommonAmbient p m R hR q inferInstance y0 →
        ∃(n : ℕ)(f : Y → EuclideanSpace ℝ (Fin n)),Function.Injective f ∧
          ∀x y,dist x y≤dist (f x) (f y) ∧ dist (f x) (f y)≤C*dist x y := by
  obtain ⟨C,hC,hall⟩ := Blowdown.all_proper_common_ambient_blowdown_limits_embed
  refine ⟨C,hC,?_⟩
  intro p m hp R hR hRtop q Y dY hY y0 hy
  exact hall p m hp R hR hRtop ((diffeomorph p m) ∘ q) Y y0
    ((sequence_common_ambient_iff p m R hR q inferInstance y0).mp hy)

 theorem diffeomorph_zero (p m : ℕ) : diffeomorph p m (0 : Space p m)=0 := by
  change coordinates p m 0=0
  exact map_zero _

 theorem fixed_pole_common_ambient {p m : ℕ} (hp : p≠0)
    {T ε : ℝ} (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,
      Geometry.IsPointedCommonAmbientApproximation (rescaledMetricSpace p m hR)
        (Blowdown.limitMetric m) (0 : Space p m) (Blowdown.limitBasepoint m) T ε := by
  filter_upwards [Blowdown.full_fixed_pole_common_ambient (m := m) hp hT hε] with R hi hR
  apply Geometry.commonAmbient_transport_source (Blowdown.fullRescaledMetricSpace p m hR)
    (rescaledMetricSpace p m hR) (Blowdown.limitMetric m)
    (diffeomorph p m).toEquiv (rescaled_coordinates_dist hR) (0 : Space p m) (Blowdown.limitBasepoint m)
  change Geometry.IsPointedCommonAmbientApproximation (Blowdown.fullRescaledMetricSpace p m hR)
    (Blowdown.limitMetric m) (diffeomorph p m (0 : Space p m)) (Blowdown.limitBasepoint m) T ε
  rw [diffeomorph_zero]
  exact hi hR

end
end RicciVerification.EuclideanRealization

#print axioms RicciVerification.EuclideanRealization.rescaledMetricSpace
#print axioms RicciVerification.EuclideanRealization.rescaledMetricSpace_dist
#print axioms RicciVerification.EuclideanRealization.rescaled_coordinates_dist
#print axioms RicciVerification.EuclideanRealization.SequenceCommonAmbient
#print axioms RicciVerification.EuclideanRealization.sequence_common_ambient_iff
#print axioms RicciVerification.EuclideanRealization.all_proper_limits_absolute_euclidean_embedding
#print axioms RicciVerification.EuclideanRealization.diffeomorph_zero
#print axioms RicciVerification.EuclideanRealization.fixed_pole_common_ambient