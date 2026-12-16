module

public import RicciVerification.BlowdownSubmissionData
public import RicciVerification.AllLimitEuclideanEmbeddings
public import RicciVerification.SourceCommonAmbientRegimes
public import RicciVerification.MetricUniqueness

/-! Identification of independently stated Proposition6.1 data with the
actual geometric constructions, and unconditional absolute embeddings.
The explicit distance-function coupling predicate retains ordinary metrics
on the entire disjoint sum. No limit-identification theorem is assumed. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.BlowdownSubmission
noncomputable section

 theorem actual_grushin_metric :
    IsGrushinMetric Grushin.riemannianMetric Grushin.positiveMetricSpace := by
  refine ⟨Grushin.riemannianMetric_inner,?_,rfl⟩
  intro x y
  rfl

 theorem actual_boundary_origin :
    IsBoundaryOrigin Grushin.positiveMetricSpace (Grushin.boundary 0) := by
  intro u
  exact Grushin.dist_to_boundary_same_central u 0

 theorem actual_y_distance (m : ℕ) (x y : YSpace Grushin.positiveMetricSpace m) :
    yDistance Grushin.positiveMetricSpace m x y=dist x y := rfl

 theorem actual_atHeight (m : ℕ) (u : ℝ) :
    atHeight Grushin.positiveMetricSpace (Grushin.boundary 0) m u=Blowdown.pointAtHeight m u := rfl

 theorem actual_sphere_distance {p m : ℕ} (hp : p≠0) {σ : ℝ} (hσ : 0<σ)
    (x y : SphereProductSpace p m) :
    sphereDistance p m σ x y=
      @dist (Blowdown.SphereProductSpace p m) (Blowdown.sphereProductPathMetric hp m σ hσ).toDist x y :=
    (Blowdown.sphereProductPathMetric_dist hp hσ x y).symm

 theorem actual_sphere_mark (p m : ℕ) : sphereMark p m=Blowdown.sphereProductBasepoint p m := rfl

 theorem actual_radial_mark (p m : ℕ) (r : ℝ) :
    radialMark p m r=Blowdown.movingFullBasepoint p m r := by
  rw [Blowdown.movingFullBasepoint,Blowdown.axisSection_apply]
  rfl

 theorem actual_at_scale_iff {Y : Type*} {p m : ℕ} (dY : MetricSpace Y)
    {R : ℝ} (hR : 0<R) (q : Cartesian.Space p m) (oY : Y) (T ε : ℝ) :
    AtScale (Cartesian.cartesianMetricSpace p m) (@dist Y dY.toDist) R q oY T ε ↔
      Geometry.IsPointedCommonAmbientApproximation (Blowdown.fullRescaledMetricSpace p m hR) dY q oY T ε :=
    Iff.rfl

 theorem actual_sequence_converges_iff {Y : Type*} {p m : ℕ} (dY : MetricSpace Y)
    (R : ℕ → ℝ) (hR : ∀i,0<R i) (q : ℕ → Cartesian.Space p m) (oY : Y) :
    SequenceConverges (Cartesian.cartesianMetricSpace p m) (@dist Y dY.toDist) R q oY ↔
      Blowdown.FullSourceSequenceCommonAmbient p m R hR q dY oY := Iff.rfl

 theorem actual_all_model_embeddings :
    ∃C : ℝ,1≤C ∧
      (∀m : ℕ,EuclideanEmbedding (yDistance Grushin.positiveMetricSpace m) (2*m+3) C) ∧
      (∀(p m : ℕ),p≠0 → ∀σ : ℝ,0<σ → EuclideanEmbedding (sphereDistance p m σ) (p+2*m+3) C) ∧
      (∀n : ℕ,EuclideanEmbedding (@dist (EuclideanSpace ℝ (Fin n)) inferInstance) n C) := by
  obtain ⟨C,hC,hY,hS,hF⟩ := Blowdown.all_limit_models_absolute_euclidean_embedding
  refine ⟨C,hC,?_,?_,hF⟩
  · intro m
    exact hY m
  · intro p m hp σ hσ
    obtain ⟨f,hfi,hf⟩ := hS p m hp σ hσ
    refine ⟨f,hfi,?_⟩
    intro x y
    simpa only [actual_sphere_distance hp hσ] using hf x y

end
end RicciVerification.BlowdownSubmission

#print axioms RicciVerification.BlowdownSubmission.actual_grushin_metric
#print axioms RicciVerification.BlowdownSubmission.actual_boundary_origin
#print axioms RicciVerification.BlowdownSubmission.actual_y_distance
#print axioms RicciVerification.BlowdownSubmission.actual_atHeight
#print axioms RicciVerification.BlowdownSubmission.actual_sphere_distance
#print axioms RicciVerification.BlowdownSubmission.actual_sphere_mark
#print axioms RicciVerification.BlowdownSubmission.actual_radial_mark
#print axioms RicciVerification.BlowdownSubmission.actual_at_scale_iff
#print axioms RicciVerification.BlowdownSubmission.actual_sequence_converges_iff
#print axioms RicciVerification.BlowdownSubmission.actual_all_model_embeddings
