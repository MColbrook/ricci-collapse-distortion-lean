module

public import RicciVerification.ClosedMainSubmissionData
public import RicciVerification.ComparisonSubmissionStatement
public import RicciVerification.ClosedCommonCollapse
public import RicciVerification.ClosedConfigurationCollapse
public import RicciVerification.CompactBallVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual canonical witnesses for the full fixed-manifold geometry.
Author: primary Codex AI. Reuses the separately credited exact normalized
source/comparison Riemannian metrics, genuine path distances, meridian maps,
canonical GH comparison and actual finite pole images. Canonical filter
reindexing, casts and kernel algebra retain pinned Lean/Mathlib/Tau Ceti
attribution. j+2 indexes an ORDINARY sequence starting at zero, so every
metric has diameter one and the curvature bound, including the first terms.
Both families use the SAME literal meridian map and pole sets. These are
actual geometry/limit conclusions, with no assumed collapse or volume bound.
The target-distortion clauses are assembled in the separate final statement.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open Filter MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
namespace RicciVerification.ClosedMainGeometry
noncomputable section
open ClosedMainSubmission
attribute [local instance] Compact.poleDimension Compact.hopfDimension

def index (j : ℕ) : ℕ := j+2

theorem index_ge_two (j : ℕ) : 2 ≤ index j := by unfold index;omega

theorem index_tendsto : Tendsto index atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop N] with j hj
  unfold index
  omega

def cap (j : ℕ) : ℝ := Pointed.growingCap (index j)

theorem cap_pos (j : ℕ) : 0<cap j := Pointed.growingCap_pos (index_ge_two j)

theorem cap_large (j : ℕ) : 16≤cap j := Pointed.growingCap_sufficient (index_ge_two j)

def gFamily (p m : ℕ) : SmoothFamily p m :=
  fun j => Compact.normalizedRiemannianMetric p m (cap j) (cap_pos j)

def hFamily (p m : ℕ) : SmoothFamily p m :=
  fun j => Comparison.normalizedRiemannianMetric p m (cap j) (cap_pos j)

def dG (p m : ℕ) : DistanceFamily p m :=
  fun j => Compact.normalizedMetricSpace p m (cap j) (cap_pos j)

def dH (p m : ℕ) : DistanceFamily p m :=
  fun j => Comparison.normalizedMetricSpace p m (cap j) (cap_pos j)

def projection (p m : ℕ) : ProjectionFamily p m :=
  fun j => Compact.normalizedProjection (p:=p) (m:=m) (cap_pos j)

def finiteSet (p m : ℕ) (j : ℕ) : Set (ClosedMainSubmission.Space p m) :=
  Closed.configuration p m (index j) (index_ge_two j)

def error (j : ℕ) : ℝ := 8/(index j : ℝ)^16

theorem gPath (p m j : ℕ) : CompactSubmission.IsPathMetric (gFamily p m j) (dG p m j) :=
  CompactSubmission.normalized_isPathMetric p m (cap_pos j)

theorem hPath (p m j : ℕ) : ComparisonSubmission.IsPathMetric (hFamily p m j) (dH p m j) :=
  ComparisonSubmission.normalized_isPathMetric p m (cap_pos j)

theorem geometry_at {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) (j : ℕ) :
    CompactSubmission.HasRicciLower (gFamily p m j) (Real.pi^2/2) ∧
    ComparisonSubmission.HasRicciLower (hFamily p m j) (Real.pi^2/2) ∧
    CompactSubmission.diameter (dG p m j)=1 ∧ ComparisonSubmission.diameter (dH p m j)=1 ∧
    ComparisonSubmission.HasNonnegativeSectional (hFamily p m j) ∧
    ComparisonSubmission.HasEuclideanEmbedding (dH p m j) := by
  refine ⟨Compact.normalizedRiemannianMetric_ricci_lower (cap_large j) hp hm,
    Comparison.normalizedRiemannianMetric_ricci_lower ((by norm_num : (1 : ℝ)≤16).trans (cap_large j))
      (by omega) (by omega),
    Compact.normalizedMetricSpace_diam p m (cap j) (cap_pos j),
    Comparison.normalizedMetricSpace_diam p m (cap j) (cap_pos j),?_,
    ComparisonSubmission.normalized_hasEuclideanEmbedding (by omega) (cap_pos j)⟩
  intro q u v
  exact Comparison.normalizedRiemannianMetric_sectional_nonneg (cap_pos j) q u v

theorem projection_meridian (p m : ℕ) : MeridianFamily (projection p m) := by
  intro j x
  change cap j*Real.arccos ((x.1 : CompactSubmission.PoleAmbient p) 0)/(Real.pi*cap j)=
    Real.arccos ((x.1 : CompactSubmission.PoleAmbient p) 0)/Real.pi
  field_simp [(cap_pos j).ne',Real.pi_pos.ne'] <;> ring

theorem projection_approximates {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) (j : ℕ) :
    0≤error j ∧ PairApproximation (dG p m j) (projection p m j) (error j) ∧
      PairApproximation (dH p m j) (projection p m j) (error j) := by
  obtain ⟨hs,hg,hh⟩ := Closed.both_meridian_approximations (p:=p) (m:=m) (by omega) (index_ge_two j)
  exact ⟨by unfold error;positivity,⟨hs,hg⟩,⟨hs,hh⟩⟩

theorem error_tendsto : Tendsto error atTop (𝓝 0) :=
  Closed.meridian_error_tendsto_zero.comp index_tendsto

theorem gGH_equals (p m j : ℕ) :
    CompactSubmission.intervalGHDistance (dG p m j) (gPath p m j).2.1=
      Closed.delta p m (index j) := by
  rw [Closed.delta,Compact.normalizedGHDistance,dif_pos (Pointed.growingCap_pos (index_ge_two j))]
  rfl

theorem hGH_equals (p m j : ℕ) :
    ComparisonSubmission.intervalGHDistance (dH p m j) (hPath p m j).2.1=
      Closed.comparisonDelta p m (index j) := by
  rw [Closed.comparisonDelta,Comparison.normalizedGHDistance,dif_pos (Pointed.growingCap_pos (index_ge_two j))]
  rfl

theorem delta_bounds {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) (j : ℕ) :
    0<Closed.delta p m (index j) ∧ 0<Closed.comparisonDelta p m (index j) ∧
      Closed.comparisonDelta p m (index j)≤(600*Real.pi)*Closed.delta p m (index j) ∧
      Closed.delta p m (index j)≤(600*Real.pi)*Closed.comparisonDelta p m (index j) := by
  have h0 := Closed.delta_pos_lt_one (p:=p) (m:=m) (by omega) (index_ge_two j)
  have h1 := Closed.comparisonDelta_bounds (p:=p) (m:=m) (by omega) (index_ge_two j)
  have hidx : (0 : ℝ)< index j := by exact_mod_cast (show 0< index j by have h:=index_ge_two j;omega)
  exact ⟨h0.1,(by positivity : (0 : ℝ)<1/(150*Real.pi*(index j : ℝ)^16)).trans_le h1.1,
    Closed.collapse_parameters_comparable (p:=p) (m:=m) (by omega) (index_ge_two j)⟩

theorem deltaG_tendsto {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) :
    Tendsto (fun j => Closed.delta p m (index j)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun j => (delta_bounds hp hm j).1.le)) ?_ error_tendsto
  apply Eventually.of_forall
  intro j
  have h := (Closed.delta_bounds (p:=p) (m:=m) (by omega) (index_ge_two j)).2
  exact h.trans (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ)≤8) (by positivity))

theorem deltaH_tendsto {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) :
    Tendsto (fun j => Closed.comparisonDelta p m (index j)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun j => (delta_bounds hp hm j).2.1.le)) ?_ error_tendsto
  apply Eventually.of_forall
  intro j
  have h := (Closed.comparisonDelta_bounds (p:=p) (m:=m) (by omega) (index_ge_two j)).2
  exact h.trans (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ)≤8) (by positivity))

theorem finite_sets {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) (j : ℕ) :
    (finiteSet p m j).Finite ∧ ∀x∈finiteSet p m j,(projection p m j x : ℝ)=0 := by
  refine ⟨Closed.configuration_finite hm (index_ge_two j),?_⟩
  intro x hx
  exact Closed.configuration_in_zero_fibre (index_ge_two j) ⟨x,hx⟩

theorem diameterRatio_tendsto {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) :
    Tendsto (fun j => @Metric.diam (ClosedMainSubmission.Space p m) (dG p m j).toPseudoMetricSpace
      (finiteSet p m j)/Closed.delta p m (index j)) atTop (𝓝 0) := by
  have h := (Closed.configurationDiameter_div_delta_tendsto_zero hp hm).comp index_tendsto
  apply h.congr'
  apply Eventually.of_forall
  intro j
  simp only [Closed.configurationDiameter,dif_pos (index_ge_two j),dG,cap,finiteSet] <;> rfl

theorem volume_agrees (p m j : ℕ) (o : ClosedMainSubmission.Space p m) :
    unitBallVolume (gFamily p m j) (dG p m j) o=
      Compact.normalizedUnitBallVolume p m (cap j) (cap_pos j) o := by
  rfl

end
end RicciVerification.ClosedMainGeometry

#print axioms RicciVerification.ClosedMainGeometry.index
#print axioms RicciVerification.ClosedMainGeometry.index_ge_two
#print axioms RicciVerification.ClosedMainGeometry.index_tendsto
#print axioms RicciVerification.ClosedMainGeometry.cap
#print axioms RicciVerification.ClosedMainGeometry.cap_pos
#print axioms RicciVerification.ClosedMainGeometry.cap_large
#print axioms RicciVerification.ClosedMainGeometry.gFamily
#print axioms RicciVerification.ClosedMainGeometry.hFamily
#print axioms RicciVerification.ClosedMainGeometry.dG
#print axioms RicciVerification.ClosedMainGeometry.dH
#print axioms RicciVerification.ClosedMainGeometry.projection
#print axioms RicciVerification.ClosedMainGeometry.finiteSet
#print axioms RicciVerification.ClosedMainGeometry.error
#print axioms RicciVerification.ClosedMainGeometry.gPath
#print axioms RicciVerification.ClosedMainGeometry.hPath
#print axioms RicciVerification.ClosedMainGeometry.geometry_at
#print axioms RicciVerification.ClosedMainGeometry.projection_meridian
#print axioms RicciVerification.ClosedMainGeometry.projection_approximates
#print axioms RicciVerification.ClosedMainGeometry.error_tendsto
#print axioms RicciVerification.ClosedMainGeometry.gGH_equals
#print axioms RicciVerification.ClosedMainGeometry.hGH_equals
#print axioms RicciVerification.ClosedMainGeometry.delta_bounds
#print axioms RicciVerification.ClosedMainGeometry.deltaG_tendsto
#print axioms RicciVerification.ClosedMainGeometry.deltaH_tendsto
#print axioms RicciVerification.ClosedMainGeometry.finite_sets
#print axioms RicciVerification.ClosedMainGeometry.diameterRatio_tendsto
#print axioms RicciVerification.ClosedMainGeometry.volume_agrees
