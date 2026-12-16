module

public import RicciVerification.BlowdownCompletedBase

/-! Genuine completed radial quotient projection and fixed-angle section.
The target is the completion of the actual positive radial-base path
metric. Its distances are transported through a proved isometry to the
closed half-space; no quotient-distance formula is postulated. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

local instance (p m : ℕ) : MetricSpace (Cartesian.Space p m) := Cartesian.cartesianMetricSpace p m
local instance (p m : ℕ) : PseudoMetricSpace (Cartesian.Space p m) :=
  (Cartesian.cartesianMetricSpace p m).toPseudoMetricSpace
local instance (p m : ℕ) : PseudoEMetricSpace (Cartesian.Space p m) :=
  (Cartesian.cartesianMetricSpace p m).toPseudoEMetricSpace
local instance (m : ℕ) : MetricSpace (ClosedBase m) := closedBaseMetric m
local instance (m : ℕ) : PseudoMetricSpace (ClosedBase m) := (closedBaseMetric m).toPseudoMetricSpace
local instance (m : ℕ) : PseudoEMetricSpace (ClosedBase m) := (closedBaseMetric m).toPseudoEMetricSpace

/-- The actual radial projection, including the polar axis. -/
def closedProjection {p m : ℕ} (q : Cartesian.Space p m) : ClosedBase m :=
    ⟨radialMap q,Real.sqrt_nonneg _⟩

/-- The actual projection to the completed positive radial-base metric. -/
def completedProjection {p m : ℕ} (q : Cartesian.Space p m) : ProjectedSpace m :=
    (completedBaseEquiv m).symm (closedProjection q)

/-- The fixed standard-angle section of the completed radial quotient. -/
def completedSection (p : ℕ) {m : ℕ} (z : ProjectedSpace m) : Cartesian.Space p m :=
    axisSection p m (completedBaseEquiv m z).val

 theorem completedProjection_dist_le {p m : ℕ} (x y : Cartesian.Space p m) :
    dist (completedProjection x) (completedProjection y)≤
      @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist x y := by
  rw [completedProjection,completedProjection,(completedBaseEquiv m).symm.dist_eq]
  exact radialMap_dist_le x y

 theorem closedProjection_axisSection {p m : ℕ} (q : ClosedBase m) :
    closedProjection (axisSection p m q.val)=q := by
  apply Subtype.ext
  exact radialMap_axisSection q.val q.property

 theorem completedProjection_section {p m : ℕ} (z : ProjectedSpace m) :
    completedProjection (completedSection p z)=z := by
  unfold completedProjection completedSection
  rw [closedProjection_axisSection]
  exact (completedBaseEquiv m).symm_apply_apply z

 theorem completedProjection_surjective (p m : ℕ) :
    Function.Surjective (@completedProjection p m) :=
    fun z => ⟨completedSection p z,completedProjection_section z⟩

 theorem completedSection_dist {p m : ℕ} (x y : ProjectedSpace m) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
        (completedSection p x) (completedSection p y)=dist x y := by
  rw [completedSection,completedSection,
    axisSection_dist (completedBaseEquiv m x).val (completedBaseEquiv m y).val
      (completedBaseEquiv m x).property (completedBaseEquiv m y).property]
  exact (completedBaseEquiv m).dist_eq x y

 theorem completedSection_isometry (p m : ℕ) : Isometry (@completedSection p m) :=
    Isometry.of_dist_eq completedSection_dist

 theorem completedProjection_positive {p m : ℕ} (a : Cartesian.WarpedBase m) :
    completedProjection (axisSection p m (Cartesian.warpedBaseToReduced a))=
      (a : ProjectedSpace m) := by
  apply (completedBaseEquiv m).injective
  rw [completedProjection,(completedBaseEquiv m).apply_symm_apply,completedBaseEquiv_coe]
  apply Subtype.ext
  exact radialMap_axisSection (Cartesian.warpedBaseToReduced a) a.1.property.le

#print axioms completedProjection_dist_le
#print axioms completedProjection_section
#print axioms completedProjection_surjective
#print axioms completedSection_dist
#print axioms completedSection_isometry
#print axioms completedProjection_positive

end
end RicciVerification.Blowdown