module

public import RicciVerification.PointedSubmissionData
public import RicciVerification.PointedProposition

/-! Witnesses for the separately stated full compact conclusion. The
pure target mentions only reviewed source data and canonical APIs; all
implementation names occur in this proof module. One actual family is
used for curvature, diameter, charts, distances, normalization, volume,
GH convergence and the exact growing finite-set pole images. -/
@[expose] public section
open Bundle TauCeti.Manifold Filter
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.PointedSubmission
noncomputable section
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension
attribute [local instance] Compact.poleDimension Compact.hopfDimension

 theorem full_compact_result {p m : ℕ} (hp : 9 ≤ p) (hm : m=1 ∨ m=2) : FullCompactResult p m := by
  obtain ⟨hGeom,hNorm,hVol,hGH,hBase,hSmooth,hCharts,hDist,hCoverage,hFinite⟩ :=
    Pointed.full_source_proposition_5_1 hp hm
  refine ⟨Cartesian.riemannianMetric p m,Cartesian.cartesianMetricSpace p m,
    (fun S hS => Compact.riemannianMetric p m S hS),
    (fun S hS => Compact.normalizedRiemannianMetric p m S hS),
    (fun S hS => Compact.pathMetricSpace p m S hS),
    (fun S hS => Compact.normalizedMetricSpace p m S hS),
    Pointed.sphereBasepoint p m,(fun S hS => Pointed.sphereMap p m S hS),
    @Pointed.pullbackTensor p m,Compact.normalizedTotalVolume p m,Compact.normalizedGHDistance p m,
    ?_,⟨rfl,rfl⟩,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Cartesian.riemannianMetric_inner p m,Cartesian.cartesianMetricSpace_edist_eq p m,
      Cartesian.cartesianMetricSpace_topology p m,Cartesian.cartesianMetricSpace_complete p m⟩
  · constructor
    · exact fun S hS => CompactSubmission.actual_isPaperMetric p m hS
    · intro S hS hS16
      have hb := hGeom S hS16
      exact ⟨hb.2.1,hb.2.2.1,hb.2.2.2⟩
  · refine ⟨?_,hVol,hGH⟩
    intro S hS
    refine ⟨CompactSubmission.normalized_isPathMetric p m hS,hNorm S hS,
      Compact.normalizedMetricSpace_diam p m S hS,?_,⟨rfl,?_⟩⟩
    · simp only [Compact.normalizedTotalVolume,dif_pos hS] <;> rfl
    · simp only [Compact.normalizedGHDistance,dif_pos hS]
      rfl
  · refine ⟨?_,?_⟩
    · exact fun S hS => ⟨Pointed.sphereMap_contMDiff p m S hS,Pointed.pullbackTensor_contDiff hS⟩
    · exact fun S hS q v w => Pointed.pullbackTensor_eq_native_inner hS q v w
  · refine ⟨hBase,hSmooth,?_⟩
    intro U hU hcl
    filter_upwards [hCharts U hU hcl] with S hN
    intro hS
    obtain ⟨e,heU,heΦ⟩ := hN hS
    refine ⟨e.target,e.symm,e.open_target,?_,?_,?_,?_,?_,?_⟩
    · rw [← heΦ,← heU]
      exact e.contMDiffOn_toFun
    · exact e.contMDiffOn_invFun
    · intro x hx
      rw [← heΦ]
      exact e.map_source (heU.symm ▸ hx)
    · intro y hy
      rw [← heU]
      exact e.map_target hy
    · intro x hx
      rw [← heΦ]
      exact e.left_inv (heU.symm ▸ hx)
    · intro y hy
      rw [← heΦ]
      exact e.right_inv hy
  · refine ⟨hDist,?_⟩
    intro T ε hT hε
    filter_upwards [hCoverage T ε hT hε] with S hN
    intro hS y hy
    apply hN hS y
    simpa only [hBase S hS] using hy
  · intro D hD
    filter_upwards [hFinite D hD] with n hN
    intro hn hS
    exact hN hn

#print axioms full_compact_result

end
end RicciVerification.PointedSubmission
