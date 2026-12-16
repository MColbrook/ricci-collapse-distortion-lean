module

public import RicciVerification.CompactSubmissionDefinitions
public import RicciVerification.CompactNormalizedMetric
public import RicciVerification.CompactGHLower
public import RicciVerification.CompactVolumeCollapse
import Mathlib.Tactic.Linarith

/-! Concrete submission-facing compact geometry. The exact tensor, actual
intrinsic distance, original topology, completeness, actual normalization,
Ricci lower bounds, diameter and sharp canonical GH rate are all tied to
the same supplied metric objects. This component does not assert the
remaining pointed smooth convergence or finite-set transfer. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000
namespace RicciVerification.CompactSubmission
noncomputable section
attribute [local instance] poleDimension hopfDimension spaceNonempty intervalNonempty

theorem actual_isPathMetric (p m : ℕ) {S : ℝ} (hS : 0 < S) :
    IsPathMetric (Compact.riemannianMetric p m S hS) (Compact.pathMetricSpace p m S hS) := by
  exact ⟨Compact.pathMetricSpace_edist_eq p m S hS,
    Compact.pathMetricSpace_topology p m S hS, Compact.pathMetricSpace_complete p m S hS⟩

/-- The genuine compact construction realizes the independently stated
exact source tensor globally, including both poles. -/
theorem actual_isPaperMetric (p m : ℕ) {S : ℝ} (hS : 0 < S) :
    IsPaperMetric S (Compact.riemannianMetric p m S hS) (Compact.pathMetricSpace p m S hS) := by
  refine ⟨?_,actual_isPathMetric p m hS⟩
  intro q u v
  rw [Compact.riemannianMetric_inner,Compact.tensor_on_spheres]
  rfl

theorem normalized_isPathMetric (p m : ℕ) {S : ℝ} (hS : 0 < S) :
    IsPathMetric (Compact.normalizedRiemannianMetric p m S hS)
      (Compact.normalizedMetricSpace p m S hS) := by
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (model p m) q) :=
    ⟨(Compact.normalizedRiemannianMetric p m S hS).toRiemannianMetric⟩
  letI : MetricSpace (Space p m) := Compact.normalizedMetricSpace p m S hS
  letI : PseudoMetricSpace (Space p m) := (Compact.normalizedMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Space p m) := (Compact.normalizedMetricSpace p m S hS).toPseudoEMetricSpace
  letI : IsRiemannianManifold (model p m) (Space p m) :=
    Compact.normalizedMetricSpace_isRiemannian p m S hS
  exact ⟨fun x y => IsRiemannianManifold.out x y,
    Compact.normalizedMetricSpace_topology p m S hS, Compact.normalizedMetricSpace_complete p m S hS⟩

theorem actual_isDiameterNormalization (p m : ℕ) {S : ℝ} (hS : 0 < S) :
    IsDiameterNormalization (Compact.riemannianMetric p m S hS)
      (Compact.normalizedRiemannianMetric p m S hS)
      (Compact.pathMetricSpace p m S hS) (Compact.normalizedMetricSpace p m S hS) := by
  exact ⟨Compact.compactDiameter_pos hS,
    Compact.normalizedRiemannianMetric_inner hS,fun _ _ => rfl⟩

/-- Exact compact source construction with its actual smooth diameter
normalization and explicit sharp GH rate, for every source parameter. -/
theorem compact_geometry_and_sharp_GH (p m : ℕ) (S : ℝ)
    (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hS : 16 ≤ S) :
    ∃ (g : SmoothMetric p m) (d : MetricSpace (Space p m))
      (gHat : SmoothMetric p m) (dHat : MetricSpace (Space p m)),
      IsPaperMetric S g d ∧ HasRicciLower g (1/(2*S^2)) ∧
      Real.pi*S ≤ diameter d ∧ diameter d ≤ Real.pi*Real.sqrt (2*((p+2*m+2 : ℝ)-1))*S ∧
      IsPathMetric gHat dHat ∧ IsDiameterNormalization g gHat d dHat ∧
      HasRicciLower gHat (Real.pi^2/2) ∧ diameter dHat = 1 ∧
      (∃ htop : dHat.toUniformSpace.toTopologicalSpace = sourceTopology p m,
        1/(150*Real.pi*Real.sqrt S) ≤ intervalGHDistance dHat htop ∧
        intervalGHDistance dHat htop ≤ 4/Real.sqrt S) := by
  have hs : 0 < S := by linarith
  refine ⟨Compact.riemannianMetric p m S hs,Compact.pathMetricSpace p m S hs,
    Compact.normalizedRiemannianMetric p m S hs,Compact.normalizedMetricSpace p m S hs,
    actual_isPaperMetric p m hs,Compact.riemannianMetric_ricci_lower hS hp hm,
    Compact.compactDiameter_lower hs,Compact.diameter_upper hS hp hm,
    normalized_isPathMetric p m hs,actual_isDiameterNormalization p m hs,
    Compact.normalizedRiemannianMetric_ricci_lower hS hp hm,
    Compact.normalizedMetricSpace_diam p m S hs,rfl,?_,?_⟩
  · exact Compact.normalized_gh_lower (by omega) (by linarith)
  · exact Compact.normalized_gh_upper (by omega) (by linarith)

/-- Uniform compact construction with actual total-volume decay. The
positive volume constant depends only on the source dimensions, while all
metric objects retain the exact source tensor and diameter normalization. -/
theorem compact_geometry_and_volume (p m : ℕ) (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 16 ≤ S →
      ∃ (g : SmoothMetric p m) (d : MetricSpace (Space p m))
        (gHat : SmoothMetric p m) (dHat : MetricSpace (Space p m)),
        IsPaperMetric S g d ∧ HasRicciLower g (1/(2*S^2)) ∧
        Real.pi*S ≤ diameter d ∧
        diameter d ≤ Real.pi*Real.sqrt (2*((p+2*m+2 : ℝ)-1))*S ∧
        IsPathMetric gHat dHat ∧ IsDiameterNormalization g gHat d dHat ∧
        HasRicciLower gHat (Real.pi^2/2) ∧ diameter dHat = 1 ∧
        (∃ htop : dHat.toUniformSpace.toTopologicalSpace = sourceTopology p m,
          1/(150*Real.pi*Real.sqrt S) ≤ intervalGHDistance dHat htop ∧
          intervalGHDistance dHat htop ≤ 4/Real.sqrt S) ∧
        totalVolume gHat ≤ C/Real.sqrt S := by
  let C := 1+Compact.volumeComparisonConstant p m
  have hC : 0 < C := by dsimp [C]; linarith [Compact.volumeComparisonConstant_nonneg p m]
  refine ⟨C,hC,?_⟩
  intro S hS
  have hs : 0 < S := by linarith
  refine ⟨Compact.riemannianMetric p m S hs,Compact.pathMetricSpace p m S hs,
    Compact.normalizedRiemannianMetric p m S hs,Compact.normalizedMetricSpace p m S hs,
    actual_isPaperMetric p m hs,Compact.riemannianMetric_ricci_lower hS hp hm,
    Compact.compactDiameter_lower hs,Compact.diameter_upper hS hp hm,
    normalized_isPathMetric p m hs,actual_isDiameterNormalization p m hs,
    Compact.normalizedRiemannianMetric_ricci_lower hS hp hm,
    Compact.normalizedMetricSpace_diam p m S hs,⟨rfl,?_,?_⟩,?_⟩
  · exact Compact.normalized_gh_lower (by omega) (by linarith)
  · exact Compact.normalized_gh_upper (by omega) (by linarith)
  · change Geometry.metricVolume (Compact.normalizedRiemannianMetric p m S hs) ≤ _
    apply (Compact.normalizedRiemannianMetric_volume_le_sqrt (p := p) (m := m) (by linarith)).trans
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg S)
    dsimp [C]
    linarith

#print axioms actual_isPaperMetric
#print axioms normalized_isPathMetric
#print axioms actual_isDiameterNormalization
#print axioms compact_geometry_and_sharp_GH
#print axioms compact_geometry_and_volume
end
end RicciVerification.CompactSubmission
