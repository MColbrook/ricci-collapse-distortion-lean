module

public import RicciVerification.GrushinDistance
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual boundary points of the paper's Grushin metric completion.
The points are limits of genuine positive-radius radial rays. The radial
coordinate extends continuously and is zero on this boundary; the original
open half-plane therefore omits these actual completion points. No boundary
embedding or comparison distance is postulated. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace RicciVerification.Grushin
noncomputable section
local instance : MetricSpace PositiveSpace := positiveMetricSpace
local instance : PseudoMetricSpace PositiveSpace := positiveMetricSpace.toPseudoMetricSpace
local instance : PseudoEMetricSpace PositiveSpace := positiveMetricSpace.toPseudoEMetricSpace
local instance : UniformSpace PositiveSpace := positiveMetricSpace.toUniformSpace

/-- The canonical positive radii approaching the singular boundary. -/
def boundaryRadius (n : ℕ) : positiveRadii :=
  ⟨1/((n : ℝ)+1),by change 0 < 1/((n : ℝ)+1); positivity⟩

/-- Actual positive points on a fixed radial ray. -/
def boundaryApprox (z : ℝ) (n : ℕ) : PositiveSpace := (boundaryRadius n,z)

/-- The same points in the genuine metric completion. -/
def boundarySeq (z : ℝ) (n : ℕ) : HalfPlane := toHalfPlane (boundaryApprox z n)

theorem boundaryRadius_tendsto :
    Tendsto (fun n => (boundaryRadius n : ℝ)) atTop (𝓝 0) :=
  by simpa only [boundaryRadius] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem boundarySeq_cauchy (z : ℝ) : CauchySeq (boundarySeq z) := by
  apply cauchySeq_of_le_tendsto_0' (fun n : ℕ => 1/((n : ℝ)+1)) _ boundaryRadius_tendsto
  intro n m hnm
  rw [boundarySeq,boundarySeq,toHalfPlane_dist,boundaryApprox,boundaryApprox,radialRay_dist]
  change |1/((n : ℝ)+1)-1/((m : ℝ)+1)| ≤ 1/((n : ℝ)+1)
  have hm : 0 ≤ 1/((m : ℝ)+1) := by positivity
  have hmn : 1/((m : ℝ)+1) ≤ 1/((n : ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  rw [abs_of_nonneg (sub_nonneg.mpr hmn)]
  linarith

local instance : Nonempty HalfPlane := ⟨toHalfPlane (boundaryApprox 0 0)⟩

/-- The actual singular-boundary point with the source central coordinate z. -/
def boundary (z : ℝ) : HalfPlane := limUnder atTop (boundarySeq z)

theorem boundarySeq_tendsto (z : ℝ) :
    Tendsto (boundarySeq z) atTop (𝓝 (boundary z)) :=
  (boundarySeq_cauchy z).tendsto_limUnder

/-- Continuous extension of the genuine positive radial coordinate. -/
def radialCompletion : HalfPlane → ℝ := UniformSpace.Completion.extension radial

theorem radialCompletion_lipschitz : LipschitzWith 1 radialCompletion :=
  radial_lipschitz.completion_extension

theorem radialCompletion_toHalfPlane (q : PositiveSpace) :
    radialCompletion (toHalfPlane q) = radial q :=
  UniformSpace.Completion.extension_coe radial_lipschitz.uniformContinuous q

theorem radialCompletion_boundary (z : ℝ) : radialCompletion (boundary z) = 0 := by
  have h1 := (radialCompletion_lipschitz.continuous.tendsto (boundary z)).comp
    (boundarySeq_tendsto z)
  have h2 : Tendsto (fun n => radialCompletion (boundarySeq z n)) atTop (𝓝 0) := by
    simpa only [boundarySeq,radialCompletion_toHalfPlane,radial,boundaryApprox] using
      boundaryRadius_tendsto
  exact tendsto_nhds_unique h1 h2

/-- These completion points really lie outside the original open half-plane. -/
theorem boundary_not_mem_range (z : ℝ) : boundary z ∉ Set.range toHalfPlane := by
  rintro ⟨q,hq⟩
  have h := congrArg radialCompletion hq
  rw [radialCompletion_toHalfPlane,radialCompletion_boundary] at h
  exact q.1.property.ne' h

/-- A completed radial ray retains exactly its Euclidean distance to radius zero. -/
theorem dist_to_boundary_same_central (r : positiveRadii) (z : ℝ) :
    dist (toHalfPlane (r,z)) (boundary z) = (r : ℝ) := by
  have h1 : Tendsto (fun n => dist (toHalfPlane (r,z)) (boundarySeq z n)) atTop
      (𝓝 (dist (toHalfPlane (r,z)) (boundary z))) :=
    tendsto_const_nhds.dist (boundarySeq_tendsto z)
  have h2 : Tendsto (fun n => dist (toHalfPlane (r,z)) (boundarySeq z n)) atTop (𝓝 (r : ℝ)) := by
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (r : ℝ)) atTop (𝓝 (r : ℝ))).sub
      boundaryRadius_tendsto).abs
    simpa only [sub_zero,abs_of_pos r.property,boundarySeq,toHalfPlane_dist,
      boundaryApprox,radialRay_dist] using h
  exact tendsto_nhds_unique h1 h2

/-- The completed boundary satisfies the actual three-segment path bound. -/
theorem boundary_distance_le_at_height (z w : ℝ) (h : positiveRadii) :
    dist (boundary z) (boundary w) ≤ 2*(h : ℝ)+|z-w|/(h : ℝ) := by
  have hd := (boundarySeq_tendsto z).dist (boundarySeq_tendsto w)
  have hb : Tendsto (fun n =>
      |(boundaryRadius n : ℝ)-(h : ℝ)|+|(boundaryRadius n : ℝ)-(h : ℝ)|+|z-w|/(h : ℝ))
      atTop (𝓝 (2*(h : ℝ)+|z-w|/(h : ℝ))) := by
    have h1 := (boundaryRadius_tendsto.sub_const (h : ℝ)).abs
    simpa only [zero_sub,abs_neg,abs_of_pos h.property,two_mul] using
      (h1.add h1).add_const (|z-w|/(h : ℝ))
  apply le_of_tendsto_of_tendsto hd hb
  filter_upwards [] with n
  rw [boundarySeq,boundarySeq,toHalfPlane_dist]
  exact three_segment_distance_le (boundaryApprox z n) (boundaryApprox w n) h

end
end RicciVerification.Grushin
