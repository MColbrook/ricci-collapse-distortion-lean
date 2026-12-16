module

public import RicciVerification.BlowdownSubmissionConvergence

/-! The full independent source Proposition6.1 statement, including all
convergence clauses and one absolute Euclidean embedding distortion.
Convergence is the explicit local common-ambient formulation in Data;
no separate GHSpace object or arbitrary-limit uniqueness is asserted. -/
@[expose] public section
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace RicciVerification.BlowdownSubmission
noncomputable section

/-- The boundary-ray specification cannot select an alternative mark. -/
 theorem completed_boundary_origin_unique (d : MetricSpace PositiveSpace)
    (b c : Completed d) (hb : IsBoundaryOrigin d b) (hc : IsBoundaryOrigin d c) : b=c := by
  letI : MetricSpace (Completed d) := completedMetric d
  letI : PseudoMetricSpace (Completed d) := (completedMetric d).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Completed d) := (completedMetric d).toPseudoEMetricSpace
  letI : UniformSpace (Completed d) := (completedMetric d).toUniformSpace
  by_contra hne
  have hpos : 0<dist b c := dist_pos.mpr hne
  let u : positiveRadii := ⟨dist b c/4,by change 0<dist b c/4;linarith only [hpos]⟩
  have htri := dist_triangle b (toCompleted d (u,0)) c
  rw [dist_comm b (toCompleted d (u,0)),hb u,hc u] at htri
  dsimp only [u] at htri
  linarith only [htri,hpos]

 theorem full_result : FullResult := by
  obtain ⟨C,hC,hY,hS,hF⟩ := actual_all_model_embeddings
  refine ⟨C,hC,Grushin.riemannianMetric,Grushin.positiveMetricSpace,actual_grushin_metric,
    Grushin.boundary 0,actual_boundary_origin,hY,hS,hF,?_⟩
  intro p m hp g d hd
  exact source_convergence_of_paper_metric hp g d hd

end
end RicciVerification.BlowdownSubmission

#print axioms RicciVerification.BlowdownSubmission.completed_boundary_origin_unique
#print axioms RicciVerification.BlowdownSubmission.full_result
