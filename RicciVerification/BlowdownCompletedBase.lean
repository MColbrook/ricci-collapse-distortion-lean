module

public import RicciVerification.BlowdownPositiveDistance
public import RicciVerification.BlowdownSection
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The completed genuine positive radial base is isometric to the closed
nonnegative radial half-space in the already constructed p=0 source
metric. Completeness, density and the extension are proved here; the
closed half-space is not assigned a replacement distance. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

/-- The nonnegative half-space inside the actual full radial--Heisenberg source. -/
def ClosedBase (m : ℕ) := {q : Reduced.Space m // 0 ≤ Reduced.radial q}

local instance (m : ℕ) : MetricSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace 0 m
local instance (m : ℕ) : PseudoMetricSpace (Reduced.Space m) :=
  (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
local instance (m : ℕ) : PseudoEMetricSpace (Reduced.Space m) :=
  (Cartesian.cartesianMetricSpace 0 m).toPseudoEMetricSpace
local instance (m : ℕ) : UniformSpace (Reduced.Space m) :=
  (Cartesian.cartesianMetricSpace 0 m).toUniformSpace
local instance (m : ℕ) : CompleteSpace (Reduced.Space m) := Cartesian.cartesianMetricSpace_complete 0 m

/-- Restriction of the genuine ambient p=0 path distance. -/
@[instance_reducible] def closedBaseMetric (m : ℕ) : MetricSpace (ClosedBase m) :=
  MetricSpace.induced Subtype.val Subtype.val_injective (Cartesian.cartesianMetricSpace 0 m)

local instance (m : ℕ) : MetricSpace (ClosedBase m) := closedBaseMetric m
local instance (m : ℕ) : PseudoMetricSpace (ClosedBase m) := (closedBaseMetric m).toPseudoMetricSpace
local instance (m : ℕ) : PseudoEMetricSpace (ClosedBase m) := (closedBaseMetric m).toPseudoEMetricSpace
local instance (m : ℕ) : UniformSpace (ClosedBase m) := (closedBaseMetric m).toUniformSpace

 theorem closedBase_isClosed (m : ℕ) : IsClosed {q : Reduced.Space m | 0 ≤ Reduced.radial q} :=
    isClosed_le continuous_const (Cartesian.du 0 m 0).continuous

 theorem closedBase_complete (m : ℕ) :
    @CompleteSpace (ClosedBase m) (closedBaseMetric m).toUniformSpace :=
    (closedBase_isClosed m).isComplete.completeSpace_coe

local instance (m : ℕ) : CompleteSpace (ClosedBase m) := closedBase_complete m

 theorem closedBase_dist {m : ℕ} (a b : ClosedBase m) :
    @dist (ClosedBase m) (closedBaseMetric m).toDist a b=
      @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist a.val b.val := rfl

/-- The actual positive-base inclusion into the closed half-space. -/
def positiveToClosed {m : ℕ} (a : Cartesian.WarpedBase m) : ClosedBase m :=
    ⟨Cartesian.warpedBaseToReduced a,a.1.property.le⟩

local instance (m : ℕ) : MetricSpace (Cartesian.WarpedBase m) := positiveBaseMetric m
local instance (m : ℕ) : PseudoMetricSpace (Cartesian.WarpedBase m) :=
  (positiveBaseMetric m).toPseudoMetricSpace
local instance (m : ℕ) : PseudoEMetricSpace (Cartesian.WarpedBase m) :=
  (positiveBaseMetric m).toPseudoEMetricSpace
local instance (m : ℕ) : UniformSpace (Cartesian.WarpedBase m) :=
  (positiveBaseMetric m).toUniformSpace

 theorem positiveToClosed_isometry (m : ℕ) : Isometry (@positiveToClosed m) := by
  apply Isometry.of_dist_eq
  intro a b
  exact (positiveBase_dist_eq a b).symm

 theorem radialMap_of_nonnegative {m : ℕ} (q : Reduced.Space m) (hq : 0 ≤ Reduced.radial q) :
    radialMap q=q := by
  apply Prod.ext
  · funext i
    change Real.sqrt (Cartesian.radiusSquared q)=q.1 i
    rw [Reduced.radiusSquared_eq,Real.sqrt_sq hq]
    have hi : i=(0 : Fin (0+1)) := by apply Fin.ext;omega
    simp only [Reduced.radial,hi]
  · rfl

/-- The smooth positive-radius projections give an actual dense approximation. -/
def closedBaseApprox {m : ℕ} (q : ClosedBase m) (n : ℕ) : Cartesian.WarpedBase m :=
    regularizedBaseMap (1/((n : ℝ)+1)) (by positivity) q.val

 theorem closedBaseApprox_tendsto {m : ℕ} (q : ClosedBase m) :
    Tendsto (fun n => positiveToClosed (closedBaseApprox q n)) atTop (𝓝 q) := by
  apply tendsto_subtype_rng.mpr
  have h := (regularizedMap_tendsto q.val).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  change Tendsto (fun n : ℕ => regularizedMap (1/((n : ℝ)+1)) q.val) atTop (𝓝 q.val)
  simpa only [Function.comp_def,radialMap_of_nonnegative q.val q.property] using h

 theorem positiveToClosed_denseRange (m : ℕ) : DenseRange (@positiveToClosed m) := by
  intro q
  apply mem_closure_of_tendsto (closedBaseApprox_tendsto q)
  exact Eventually.of_forall (fun n => ⟨closedBaseApprox q n,rfl⟩)

/-- Completion of the genuine positive radial-base path metric. -/
abbrev ProjectedSpace (m : ℕ) := UniformSpace.Completion (Cartesian.WarpedBase m)

noncomputable instance projectedMetric (m : ℕ) : MetricSpace (ProjectedSpace m) := inferInstance
instance projectedComplete (m : ℕ) : CompleteSpace (ProjectedSpace m) := inferInstance

/-- The canonical extension of the actual positive inclusion. -/
def completedBaseMap (m : ℕ) : ProjectedSpace m → ClosedBase m :=
    UniformSpace.Completion.extension positiveToClosed

 theorem completedBaseMap_isometry (m : ℕ) : Isometry (completedBaseMap m) :=
    (positiveToClosed_isometry m).completion_extension

 theorem completedBaseMap_coe {m : ℕ} (a : Cartesian.WarpedBase m) :
    completedBaseMap m (a : ProjectedSpace m)=positiveToClosed a :=
    UniformSpace.Completion.extension_coe (positiveToClosed_isometry m).uniformContinuous a

 theorem completedBaseMap_surjective (m : ℕ) : Function.Surjective (completedBaseMap m) := by
  have hclosed : IsClosed (Set.range (completedBaseMap m)) :=
    (completedBaseMap_isometry m).isClosedEmbedding.isClosed_range
  have hsub : Set.range (@positiveToClosed m) ⊆ Set.range (completedBaseMap m) := by
    rintro q ⟨a,rfl⟩
    exact ⟨(a : ProjectedSpace m),completedBaseMap_coe a⟩
  have hd : Dense (Set.range (completedBaseMap m)) := by
    intro q
    exact (closure_mono hsub) (positiveToClosed_denseRange m q)
  intro q
  have hq := hd q
  rw [hclosed.closure_eq] at hq
  exact hq

/-- An actual isometric identification, not an assumed completion model. -/
def completedBaseEquiv (m : ℕ) : ProjectedSpace m ≃ᵢ ClosedBase m where
  toEquiv := Equiv.ofBijective (completedBaseMap m)
    ⟨(completedBaseMap_isometry m).injective,completedBaseMap_surjective m⟩
  isometry_toFun := completedBaseMap_isometry m

 theorem completedBaseEquiv_coe {m : ℕ} (a : Cartesian.WarpedBase m) :
    completedBaseEquiv m (a : ProjectedSpace m)=positiveToClosed a := completedBaseMap_coe a

#print axioms closedBase_complete
#print axioms positiveToClosed_isometry
#print axioms positiveToClosed_denseRange
#print axioms completedBaseMap_isometry
#print axioms completedBaseMap_surjective
#print axioms completedBaseEquiv

end
end RicciVerification.Blowdown