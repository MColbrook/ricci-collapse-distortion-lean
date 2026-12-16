module

public import RicciVerification.MainSubmissionData

/-! Canonical-only statements for the full closed and volume conclusions.
Author: primary Codex AI. Imports only the separately credited canonical
source/Main statement data and its pinned Mathlib/Tau Ceti dependencies;
no closed geometry, NY, embedding or distortion proof supplier is imported.
Every conclusion binds the SAME smooth metrics, actual path distances,
meridian projections and finite pole sets. The GH parameters are ACTUAL
canonical distances to the unit interval. Unit-ball volume uses the supplied
smooth metric's genuine Riemannian measure and the SAME path distance.
The standard distortion domain is D>=1 and one positive scale serves all
pairs. Constants/thresholds precede all maps and underlying measures. The
m=2 branch gives Hilbert and L1 bounds on the SAME sets/metrics. Dimension
choices retain exactly S^(d-3)xS3 and S^(d-5)xS5. These are statement data,
not proofs or premises of the source results.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Bundle Filter MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
universe u v w
namespace RicciVerification.ClosedMainSubmission
noncomputable section
attribute [local instance] CompactSubmission.poleDimension CompactSubmission.hopfDimension
attribute [local instance] BlowdownSubmission.realContinuousAdd
  BlowdownSubmission.realSmulComm BlowdownSubmission.realContinuousConstSMul
  BlowdownSubmission.twoAtLeastTwo BlowdownSubmission.threeAtLeastTwo
  BlowdownSubmission.successorNeZero
  MainSubmission.fourAtLeastTwo MainSubmission.sixHundredAtLeastTwo
attribute [local instance 20000] MainSubmission.realIsTopologicalAddGroup MainSubmission.realAlgebraSmulComm
open MainSubmission

abbrev Space (p m : ℕ) := CompactSubmission.Space p m
abbrev SmoothMetric (p m : ℕ) := CompactSubmission.SmoothMetric p m
abbrev SmoothFamily (p m : ℕ) := ℕ → SmoothMetric p m
abbrev DistanceFamily (p m : ℕ) := ℕ → MetricSpace (Space p m)
abbrev ProjectionFamily (p m : ℕ) := ℕ → Space p m → Set.Icc (0 : ℝ) 1

/-- Canonical model witnesses prevent module-local proof-cache owners from
entering the otherwise unchanged Riemannian-volume definition. -/
theorem modelFinite (p m : ℕ) :
    Module.Finite ℝ (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1))) :=
  inferInstance

theorem modelManifoldOne (p m : ℕ) :
    IsManifold (CompactSubmission.model p m) 1 (Space p m) := inferInstance

/-- This is the literal zero dictionary used by finite-coordinate numerals. -/
theorem poleNeZero (p : ℕ) :
    @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat 0)) (p+2) := inferInstance

attribute [local instance] modelFinite modelManifoldOne
attribute [local instance 20000] poleNeZero

def HilbertDistortionLower {p m : ℕ} (d : MetricSpace (Space p m))
    (E : Set (Space p m)) (b : ℝ) : Prop :=
  ∀(𝕜 : Type u)(H : Type v) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H],
    ∀(f : E → H)(D a : ℝ),1≤D → 0<a →
      PairBounds (@dist _ d.toDist) E f D a → b≤D

def ScalarDistortionLower {p m : ℕ} (d : MetricSpace (Space p m))
    (E : Set (Space p m)) (s : ℝ≥0∞) (b : ℝ) : Prop :=
  ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω),
    ∀(f : E → Lp ℝ s μ)(D a : ℝ),1≤D → 0<a →
      PairBounds (@dist _ d.toDist) E f D a → b≤D

def PairApproximation {p m : ℕ} (d : MetricSpace (Space p m))
    (P : Space p m → Set.Icc (0 : ℝ) 1) (error : ℝ) : Prop :=
  Function.Surjective P ∧ ∀x y,|@dist _ d.toDist x y-dist (P x) (P y)|≤error

def MeridianFamily {p m : ℕ} (P : ProjectionFamily p m) : Prop :=
  ∀j x,(P j x : ℝ)=Real.arccos ((x.1 : CompactSubmission.PoleAmbient p) 0)/Real.pi

/-- Actual Riemannian open unit-ball volume; no volume-lower-bound hypothesis. -/
def unitBallVolume {p m : ℕ} (g : SmoothMetric p m) (d : MetricSpace (Space p m))
    (o : Space p m) : ℝ :=
  letI : RiemannianBundle (fun q : Space p m => TangentSpace (CompactSubmission.model p m) q) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle
      (EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (2*m+1)))
      (fun q : Space p m => TangentSpace (CompactSubmission.model p m) q) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  (TauCeti.riemannianVolume (CompactSubmission.model p m) (Space p m)).real
    (@Metric.ball _ d.toPseudoMetricSpace o 1)

/-- One pair of metric families and one finite family carry ALL clauses. -/
def ClosedFamiliesResult (p m : ℕ) (cH cL : ℝ) : Prop :=
  ∃(g h : SmoothFamily p m)(dG dH : DistanceFamily p m)
    (P : ProjectionFamily p m)(E : ℕ → Set (Space p m))(error : ℕ → ℝ),
    ∃gPath : ∀j,CompactSubmission.IsPathMetric (g j) (dG j),
    ∃hPath : ∀j,ComparisonSubmission.IsPathMetric (h j) (dH j),
    let deltaG := fun j => CompactSubmission.intervalGHDistance (dG j) (gPath j).2.1
    let deltaH := fun j => ComparisonSubmission.intervalGHDistance (dH j) (hPath j).2.1
    (∀j,CompactSubmission.HasRicciLower (g j) (Real.pi^2/2) ∧
      ComparisonSubmission.HasRicciLower (h j) (Real.pi^2/2) ∧
      CompactSubmission.diameter (dG j)=1 ∧ ComparisonSubmission.diameter (dH j)=1 ∧
      ComparisonSubmission.HasNonnegativeSectional (h j) ∧
      ComparisonSubmission.HasEuclideanEmbedding (dH j)) ∧
    MeridianFamily P ∧
    (∀j,0≤error j ∧ PairApproximation (dG j) (P j) (error j) ∧
      PairApproximation (dH j) (P j) (error j)) ∧
    Tendsto error atTop (𝓝 0) ∧
    (∀j,0<deltaG j ∧ 0<deltaH j ∧
      deltaH j≤(600*Real.pi)*deltaG j ∧ deltaG j≤(600*Real.pi)*deltaH j) ∧
    Tendsto deltaG atTop (𝓝 0) ∧ Tendsto deltaH atTop (𝓝 0) ∧
    (∀j,(E j).Finite ∧ ∀x∈E j,(P j x : ℝ)=0) ∧
    Tendsto (fun j => @Metric.diam _ (dG j).toPseudoMetricSpace (E j)/deltaG j) atTop (𝓝 0) ∧
    (∀ᶠj : ℕ in atTop,
      HilbertDistortionLower.{u,v} (dG j) (E j) (cH*Real.log (1/deltaG j)^((1 : ℝ)/4)) ∧
      HilbertDistortionLower.{u,v} (dG j) Set.univ (cH*Real.log (1/deltaG j)^((1 : ℝ)/4)) ∧
      (m=2 → ScalarDistortionLower.{w} (dG j) (E j) 1 (cL*Real.log (1/deltaG j)^((1 : ℝ)/4)) ∧
        ScalarDistortionLower.{w} (dG j) Set.univ 1 (cL*Real.log (1/deltaG j)^((1 : ℝ)/4))))

/-- Full Theorem1.2, with the exact product spheres and absolute positive constants. -/
def FullClosedResult : Prop :=
  ∃cH cL : ℝ,0<cH ∧ 0<cL ∧
    (∀d : ℕ,13≤d → ∃p : ℕ,9≤p ∧ p+4=d ∧ p+1=d-3 ∧ ClosedFamiliesResult.{u,v,w} p 1 cH cL) ∧
    (∀d : ℕ,15≤d → ∃p : ℕ,9≤p ∧ p+6=d ∧ p+1=d-5 ∧ ClosedFamiliesResult.{u,v,w} p 2 cH cL)

def VolumeExample (p m : ℕ) (cH cL volume : ℝ) : Prop :=
  ∃(g : SmoothMetric p m)(d : MetricSpace (Space p m)),
    CompactSubmission.IsPathMetric g d ∧ CompactSubmission.HasRicciLower g (Real.pi^2/2) ∧
    CompactSubmission.diameter d=1 ∧ (∀o : Space p m,volume<unitBallVolume g d o) ∧
    HilbertDistortionLower.{u,v} d Set.univ (cH*Real.log (1/volume)^((1 : ℝ)/4)) ∧
    (m=2 → ScalarDistortionLower.{w} d Set.univ 1 (cL*Real.log (1/volume)^((1 : ℝ)/4)))

/-- Full Corollary5.3. The SAME selected metric has every-center STRICT volume
and BOTH target bounds when m=2; no two independently selected witnesses. -/
def FullVolumeResult : Prop :=
  (∀d : ℕ,13≤d → ∃p : ℕ,9≤p ∧ p+4=d ∧
    ∃cH cL v0 : ℝ,0<cH ∧ 0<cL ∧ 0<v0 ∧ v0≤1 ∧
      ∀volume : ℝ,0<volume → volume<v0 → VolumeExample.{u,v,w} p 1 cH cL volume) ∧
  (∀d : ℕ,15≤d → ∃p : ℕ,9≤p ∧ p+6=d ∧
    ∃cH cL v0 : ℝ,0<cH ∧ 0<cL ∧ 0<v0 ∧ v0≤1 ∧
      ∀volume : ℝ,0<volume → volume<v0 → VolumeExample.{u,v,w} p 2 cH cL volume)

end
end RicciVerification.ClosedMainSubmission

#print axioms RicciVerification.ClosedMainSubmission.Space
#print axioms RicciVerification.ClosedMainSubmission.SmoothMetric
#print axioms RicciVerification.ClosedMainSubmission.SmoothFamily
#print axioms RicciVerification.ClosedMainSubmission.DistanceFamily
#print axioms RicciVerification.ClosedMainSubmission.ProjectionFamily
#print axioms RicciVerification.ClosedMainSubmission.HilbertDistortionLower
#print axioms RicciVerification.ClosedMainSubmission.ScalarDistortionLower
#print axioms RicciVerification.ClosedMainSubmission.PairApproximation
#print axioms RicciVerification.ClosedMainSubmission.MeridianFamily
#print axioms RicciVerification.ClosedMainSubmission.unitBallVolume
#print axioms RicciVerification.ClosedMainSubmission.ClosedFamiliesResult
#print axioms RicciVerification.ClosedMainSubmission.FullClosedResult
#print axioms RicciVerification.ClosedMainSubmission.VolumeExample
#print axioms RicciVerification.ClosedMainSubmission.FullVolumeResult
#print axioms RicciVerification.ClosedMainSubmission.modelFinite
#print axioms RicciVerification.ClosedMainSubmission.modelManifoldOne
#print axioms RicciVerification.ClosedMainSubmission.poleNeZero
