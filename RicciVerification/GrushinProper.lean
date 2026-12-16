module

public import RicciVerification.GrushinClosedCoordinates
public import RicciVerification.GrushinCentralBound
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! Properness of the genuine completed Grushin path metric. Compact
coordinate-box images and density of actual positive points supply all
closed balls. Coordinate surjectivity and properness are conclusions,
never hypotheses. Canonical compactness/completion tools are reused
from pinned Mathlib, Apache-2.0. -/
@[expose] public section
open Filter Set
open scoped Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Grushin
noncomputable section
local instance : MetricSpace PositiveSpace := positiveMetricSpace
local instance : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance : UniformSpace PositiveSpace := positiveMetricSpace.toUniformSpace

 def referencePositive : PositiveSpace := (⟨1,by change (0 : ℝ)<1; norm_num⟩,0)
 def referencePoint : HalfPlane := toHalfPlane referencePositive

 def compactCoordinateImage (R : ℝ) : Set HalfPlane :=
    (fun q : ℝ≥0 × ℝ => closedCentral q.1 q.2) ''
      ((Icc 0 (Real.toNNReal (R+2))) ×ˢ (Icc (-((R+2)*(R+1))) ((R+2)*(R+1))))

 theorem compactCoordinateImage_isCompact (R : ℝ) : IsCompact (compactCoordinateImage R) :=
    closedCentral_box_isCompact _ _

 theorem positive_point_mem_compactCoordinateImage {R : ℝ} (hR : 0≤R) (q : PositiveSpace)
    (hd : dist referencePoint (toHalfPlane q)<R+1) :
    toHalfPlane q∈compactCoordinateImage R := by
  have hd0 : 0≤@dist PositiveSpace positiveMetricSpace.toDist referencePositive q := dist_nonneg
  rw [referencePoint,toHalfPlane_dist] at hd
  have hrad := radial_dist_le referencePositive q
  have hcentral := central_distance_bound referencePositive q
  change |(1 : ℝ)-(q.1 : ℝ)|≤@dist PositiveSpace positiveMetricSpace.toDist referencePositive q at hrad
  change |q.2-(0 : ℝ)|≤(1+@dist PositiveSpace positiveMetricSpace.toDist referencePositive q)*
    @dist PositiveSpace positiveMetricSpace.toDist referencePositive q at hcentral
  rw [sub_zero] at hcentral
  have hu : (q.1 : ℝ)≤R+2 := by
    have hab := le_abs_self ((q.1 : ℝ)-1)
    rw [abs_sub_comm] at hrad
    linarith
  have hz : |q.2|≤(R+2)*(R+1) := by
    apply hcentral.trans
    exact mul_le_mul (by linarith only [hd]) hd.le hd0 (by linarith)
  refine ⟨(⟨q.1,q.1.property.le⟩,q.2),?_,closedCentral_positive q⟩
  refine ⟨⟨by positivity,?_⟩,abs_le.mp hz⟩
  change (q.1 : ℝ)≤((Real.toNNReal (R+2) : ℝ≥0) : ℝ)
  simpa only [Real.coe_toNNReal _ (by linarith : 0≤R+2)] using hu

 /-- Density puts every completed ball inside a fixed compact coordinate
 image. No assumption that all completion points have coordinates is used. -/
 theorem reference_closedBall_isCompact {R : ℝ} (hR : 0≤R) :
    IsCompact (Metric.closedBall referencePoint R) := by
  let S : Set HalfPlane := toHalfPlane '' {q : PositiveSpace | dist referencePoint (toHalfPlane q)<R+1}
  have hsub : S⊆compactCoordinateImage R := by
    rintro y ⟨q,hq,rfl⟩
    exact positive_point_mem_compactCoordinateImage hR q hq
  apply (compactCoordinateImage_isCompact R).of_isClosed_subset Metric.isClosed_closedBall
  intro x hx
  have hcl : x∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp denseRange_toHalfPlane x (min ε 1)
      (lt_min hε zero_lt_one)
    have hxR : dist referencePoint x≤R := by
      simpa only [Metric.mem_closedBall,dist_comm] using hx
    have hq1 : dist x (toHalfPlane q)<1 := hq.trans_le (min_le_right _ _)
    have hmem : dist referencePoint (toHalfPlane q)<R+1 := by
      have ht := dist_triangle referencePoint x (toHalfPlane q)
      linarith only [ht,hxR,hq1]
    exact ⟨toHalfPlane q,⟨q,hmem,rfl⟩,hq.trans_le (min_le_left _ _)⟩
  exact (closure_minimal hsub (compactCoordinateImage_isCompact R).isClosed) hcl

 /-- The actual path-metric completion is proper. -/
 instance halfPlaneProper : ProperSpace HalfPlane := by
  apply ProperSpace.of_isCompact_closedBall_of_le (0 : ℝ)
  intro q T hT
  have hR : 0≤dist referencePoint q+T := add_nonneg dist_nonneg hT
  apply (reference_closedBall_isCompact hR).of_isClosed_subset Metric.isClosed_closedBall
  intro x hx
  have hxT : dist x q≤T := hx
  change dist x referencePoint≤dist referencePoint q+T
  have ht := dist_triangle x q referencePoint
  rw [dist_comm q referencePoint] at ht
  linarith only [ht,hxT]

#print axioms compactCoordinateImage_isCompact
#print axioms positive_point_mem_compactCoordinateImage
#print axioms reference_closedBall_isCompact
#print axioms halfPlaneProper
end
end RicciVerification.Grushin