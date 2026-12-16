module

public import RicciVerification.GrushinBoundary
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Actual closed coordinates for the genuine Grushin completion.
The map is constructed from positive points and the proved boundary;
uniform radial approximation proves continuity at the singular axis.
No coordinate surjectivity or properness is assumed. Canonical completion
and uniform-limit continuity proofs are reused from pinned Mathlib,
Apache-2.0, with the actual radial distances proved in GrushinBoundary. -/
@[expose] public section
open Filter Set
open scoped Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Grushin
noncomputable section
local instance : MetricSpace PositiveSpace := positiveMetricSpace
local instance : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance : UniformSpace PositiveSpace := positiveMetricSpace.toUniformSpace

/-- Actual completed point with nonnegative radial and real central coordinates. -/
def closedCentral (u : ℝ≥0) (z : ℝ) : HalfPlane :=
  if hu : 0<(u : ℝ) then toHalfPlane (⟨u,hu⟩,z) else boundary z

theorem closedCentral_positive (q : PositiveSpace) :
    closedCentral ⟨q.1,q.1.property.le⟩ q.2=toHalfPlane q := by
  unfold closedCentral
  split_ifs with h
  · rfl
  · exact (h q.1.property).elim

/-- Genuine positive-radius approximation, with a uniform radial error. -/
def closedCentralApprox (n : ℕ) (q : ℝ≥0 × ℝ) : HalfPlane :=
  toHalfPlane (⟨max (q.1 : ℝ) (boundaryRadius n),
    (boundaryRadius n).property.trans_le (le_max_right _ _)⟩,q.2)

theorem closedCentralApprox_continuous (n : ℕ) : Continuous (closedCentralApprox n) := by
  have hr : Continuous (fun q : ℝ≥0 × ℝ => max (q.1 : ℝ) (boundaryRadius n)) :=
    (NNReal.continuous_coe.comp continuous_fst).max continuous_const
  have hp : Continuous (fun q : ℝ≥0 × ℝ =>
      (⟨max (q.1 : ℝ) (boundaryRadius n),
        (boundaryRadius n).property.trans_le (le_max_right _ _)⟩ : positiveRadii)) :=
    hr.subtype_mk _
  exact UniformSpace.Completion.coe_isometry.continuous.comp (hp.prodMk continuous_snd)

theorem closedCentralApprox_dist_le (n : ℕ) (q : ℝ≥0 × ℝ) :
    dist (closedCentral q.1 q.2) (closedCentralApprox n q)≤(boundaryRadius n : ℝ) := by
  by_cases hu : 0<(q.1 : ℝ)
  · rw [closedCentral,dite_eq_left hu,closedCentralApprox,toHalfPlane_dist,radialRay_dist]
    change |(q.1 : ℝ)-max (q.1 : ℝ) (boundaryRadius n)|≤(boundaryRadius n : ℝ)
    rw [abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]
    by_cases h : (q.1 : ℝ)≤(boundaryRadius n : ℝ)
    · rw [max_eq_right h]
      linarith [q.1.property]
    · rw [max_eq_left (le_of_not_ge h)]
      have hn : 0<(boundaryRadius n : ℝ) := (boundaryRadius n).property
      linarith
  · have hzero : (q.1 : ℝ)=0 := le_antisymm (le_of_not_gt hu) q.1.property
    rw [closedCentral,dite_eq_right hu,closedCentralApprox]
    have he : max (q.1 : ℝ) (boundaryRadius n)=(boundaryRadius n : ℝ) := by
      rw [hzero,max_eq_right (boundaryRadius n).property.le]
    have hdist := dist_to_boundary_same_central
      (⟨max (q.1 : ℝ) (boundaryRadius n),
        (boundaryRadius n).property.trans_le (le_max_right _ _)⟩ : positiveRadii) q.2
    rw [dist_comm,hdist]
    exact he.le

/-- The approximation is uniform even over all central coordinates. -/
theorem closedCentralApprox_tendstoUniformly :
    TendstoUniformly closedCentralApprox (fun q : ℝ≥0 × ℝ => closedCentral q.1 q.2) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hn := boundaryRadius_tendsto.eventually (gt_mem_nhds hε)
  filter_upwards [hn] with n hn q
  exact (closedCentralApprox_dist_le n q).trans_lt hn

/-- Joint continuity, including the actual singular boundary. -/
theorem closedCentral_continuous :
    Continuous (fun q : ℝ≥0 × ℝ => closedCentral q.1 q.2) :=
  closedCentralApprox_tendstoUniformly.continuous
    (Filter.Eventually.of_forall closedCentralApprox_continuous).frequently

/-- Every bounded closed coordinate box has a genuinely compact image
in the actual completed path metric, with no surjectivity premise. -/
theorem closedCentral_box_isCompact (B : ℝ≥0) (C : ℝ) :
    IsCompact ((fun q : ℝ≥0 × ℝ => closedCentral q.1 q.2) ''
      ((Icc 0 B) ×ˢ (Icc (-C) C))) :=
  (isCompact_Icc.prod isCompact_Icc).image closedCentral_continuous

#print axioms closedCentral_positive
#print axioms closedCentralApprox_continuous
#print axioms closedCentralApprox_dist_le
#print axioms closedCentralApprox_tendstoUniformly
#print axioms closedCentral_continuous
#print axioms closedCentral_box_isCompact
end
end RicciVerification.Grushin