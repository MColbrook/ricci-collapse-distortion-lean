module

public import RicciVerification.BlowdownSubmissionData
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Canonical statement data for the full open-manifold and finite results.

Author: mathematical_review Codex AI. This implements a separately credited
AI draft, with primary elaboration fixes as recorded. The author participated
in shared NY/CK/corona and source-limit planning and authored imported
supporting proofs elsewhere; those roles are excluded from independent
implementation review. This data module imports only the existing canonical
source definitions and canonical Mathlib/Tau Ceti dependencies. It imports
no NY, distortion, embedding, compactness or convergence proof supplier.

All source distances below explicitly use the supplied metric. CommonAmbient
is the existing ordinary metric on the WHOLE disjoint sum, with the original
radius slack. Proper limits are quantified by that exact relation, not by an
unproved equivalence with an external GHSpace library. A fixed-basepoint
limit is an ACTUALLY EXISTING proper target, chosen before every fixed mark
and every positive divergent scale sequence; there is no subsequence.

The combined open/finite statement binds one metric and ONE finite family
for all cardinality, separation, Hilbert and (in the m=2 branch) L1 clauses.
One absolute limit constant precedes all dimensions and all moving limits.
The separate finite-profile statement retains actual LatticeData sets,
all compatible exact paper metrics and constants before measure spaces,
source parameters, maps and pair scales. It includes both orientations of
the inequalities and both exceptional L1 endpoints.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Bundle Manifold Filter MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
universe u v w
namespace RicciVerification.MainSubmission
noncomputable section

/-- Canonical proof witnesses, named before use so independent compilation and
inlining do not choose different anonymous proof owners. AI repair: lean_reuse_review. -/
theorem realIsTopologicalAddGroup :
    @IsTopologicalAddGroup ℝ
      (@UniformSpace.toTopologicalSpace ℝ
        (@PseudoMetricSpace.toUniformSpace ℝ
          (@SeminormedAddCommGroup.toPseudoMetricSpace ℝ
            (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup))))
      (@AddCommGroup.toAddGroup ℝ
        (@SeminormedAddCommGroup.toAddCommGroup ℝ
          (@NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup))) := inferInstance

/-- The algebra action and multiplication action are fixed separately by name. -/
theorem realAlgebraSmulComm :
    @SMulCommClass ℝ ℝ ℝ
      (@Algebra.toSMul ℝ ℝ Real.instCommSemiring
        (@CommSemiring.toSemiring ℝ Real.instCommSemiring)
        (@Algebra.id ℝ Real.instCommSemiring))
      (@instSMulOfMul ℝ
        (@Distrib.toMul ℝ
          (@instDistribOfSemiring ℝ (@CommSemiring.toSemiring ℝ Real.instCommSemiring)))) :=
  @Algebra.to_smulCommClass ℝ ℝ Real.instCommSemiring
    (@CommSemiring.toSemiring ℝ Real.instCommSemiring)
    (@Algebra.id ℝ Real.instCommSemiring)
theorem fourAtLeastTwo : (4 : ℕ).AtLeastTwo := inferInstance
theorem sixHundredAtLeastTwo : (600 : ℕ).AtLeastTwo := inferInstance

attribute [local instance] BlowdownSubmission.realContinuousAdd
  BlowdownSubmission.realSmulComm BlowdownSubmission.realContinuousConstSMul
  BlowdownSubmission.twoAtLeastTwo BlowdownSubmission.threeAtLeastTwo
  BlowdownSubmission.successorNeZero
  fourAtLeastTwo sixHundredAtLeastTwo
attribute [local instance 20000] realIsTopologicalAddGroup realAlgebraSmulComm

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev SmoothMetric (d : ℕ) :=
  ContMDiffRiemannianMetric 𝓘(ℝ,Space d) ∞ (Space d)
    (fun q : Space d => TangentSpace 𝓘(ℝ,Space d) q)

/-- Literal source lower and upper inequalities with ONE common pair scale. -/
def PairBounds {X V : Type*} [Sub V] [Norm V]
    (dx : X → X → ℝ) (E : Set X) (f : E → V) (D a : ℝ) : Prop :=
  ∀x y,a*dx x.val y.val≤‖f y-f x‖ ∧ ‖f y-f x‖≤D*a*dx x.val y.val

/-- Any genuine positive source pair forces D>=1 directly from PairBounds.
No target convexity, completeness or nonemptiness convention is used. -/
theorem pairBounds_distortion_ge_one {X V : Type*} [Sub V] [Norm V]
    {dx : X → X → ℝ} {E : Set X} {f : E → V} {D a : ℝ}
    (ha : 0<a) (hmap : PairBounds dx E f D a)
    (hpair : ∃x y : E,0<dx x.val y.val) : 1≤D := by
  obtain ⟨x,y,hxy⟩ := hpair
  apply le_of_mul_le_mul_left (a:=a*dx x.val y.val) ?_ (mul_pos ha hxy)
  calc
    (a*dx x.val y.val)*1=a*dx x.val y.val := mul_one _
    _≤D*a*dx x.val y.val := (hmap x y).1.trans (hmap x y).2
    _=(a*dx x.val y.val)*D := by ring

theorem pairBounds_distortion_nonneg {X V : Type*} [Sub V] [Norm V]
    {dx : X → X → ℝ} {E : Set X} {f : E → V} {D a : ℝ}
    (ha : 0<a) (hmap : PairBounds dx E f D a)
    (hpair : ∃x y : E,0<dx x.val y.val) : 0≤D :=
  (by norm_num : (0 : ℝ)≤1).trans (pairBounds_distortion_ge_one ha hmap hpair)

def HilbertLower {X : Type*} (dx : X → X → ℝ) (E : Set X) (b : ℝ) : Prop :=
  ∀(𝕜 : Type u)(H : Type v) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H],
    ∀(f : E → H)(D a : ℝ),0<a → PairBounds dx E f D a → b≤D

def ScalarLower {X : Type*} (dx : X → X → ℝ) (E : Set X) (s : ℝ≥0∞) (b : ℝ) : Prop :=
  ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω),
    ∀(f : E → Lp ℝ s μ)(D a : ℝ),0<a → PairBounds dx E f D a → b≤D

/-- The upper witness is an ACTUAL real scalar Ls space. For s=2 this
is a Hilbert upper witness with its canonical original L2 norm. -/
def ScalarUpper {X : Type*} (dx : X → X → ℝ) (E : Set X) (s : ℝ≥0∞) (b : ℝ) : Prop :=
  ∃(Ω : Type)(mΩ : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := mΩ
    ∃(μ : Measure Ω)(f : E → Lp ℝ s μ)(a : ℝ),0<a ∧ PairBounds dx E f b a

def NoQuasiIsometricHilbert {X : Type*} (dx : X → X → ℝ) : Prop :=
  ∀(𝕜 : Type u)(H : Type v) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H],
    ¬∃(f : X → H)(A B : ℝ),1≤A ∧ 0≤B ∧
      ∀x y,dx x y/A-B≤‖f y-f x‖ ∧ ‖f y-f x‖≤A*dx x y+B

def NoQuasiIsometricL1 {X : Type*} (dx : X → X → ℝ) : Prop :=
  ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω),
    ¬∃(f : X → Lp ℝ 1 μ)(A B : ℝ),1≤A ∧ 0≤B ∧
      ∀x y,dx x y/A-B≤‖f y-f x‖ ∧ ‖f y-f x‖≤A*dx x y+B

/-- Smoothness, the ACTUAL intrinsic path distance, completeness, the
original Euclidean topology and strictly positive Ricci are all retained. -/
def CompletePositiveMetric {d : ℕ} (g : SmoothMetric d) (dX : MetricSpace (Space d)) : Prop :=
  @CompleteSpace (Space d) dX.toUniformSpace ∧
    dX.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace (Space d)) ∧
    (∀x y : Space d,@edist _ dX.toEDist x y=
      letI : RiemannianBundle (fun q : Space d => TangentSpace 𝓘(ℝ,Space d) q) :=
        ⟨g.toRiemannianMetric⟩
      riemannianEDist 𝓘(ℝ,Space d) x y) ∧
    ∀(x : Space d)(v : TangentSpace 𝓘(ℝ,Space d) x),v≠0 → 0<g.ricciTensor x v v

def SequenceConverges {X Y : Type*} (dx : X → X → ℝ) (dy : Y → Y → ℝ)
    (R : ℕ → ℝ) (q : ℕ → X) (y0 : Y) : Prop :=
  ∀T : ℝ,0<T → ∀ε : ℝ,0<ε → ∀ᶠi : ℕ in atTop,
    BlowdownSubmission.CommonAmbient (fun x y => dx x y/R i) dy (q i) y0 T ε

/-- Every proper moving-basepoint limit has the same absolute distortion
bound. Convergence here is the definition of a supplied pointed limit,
not an assumed isometry to a selected model or a limit-existence premise. -/
def AllProperLimitsEmbed {X : Type*} (dx : X → X → ℝ) (C : ℝ) : Prop :=
  ∀(R : ℕ → ℝ),(∀i,0<R i) → Tendsto R atTop atTop → ∀q : ℕ → X,
    ∀(Y : Type w)(dY : MetricSpace Y),@ProperSpace Y dY.toPseudoMetricSpace →
      ∀y0 : Y,SequenceConverges dx (@dist Y dY.toDist) R q y0 →
        ∃(n : ℕ)(f : Y → EuclideanSpace ℝ (Fin n)),Function.Injective f ∧
          ∀x y,@dist Y dY.toDist x y≤dist (f x) (f y) ∧
            dist (f x) (f y)≤C*@dist Y dY.toDist x y

/-- One actual proper limit target works for every fixed source point and
every whole divergent positive scale sequence; no extraction is allowed. -/
def FixedBasepointLimitExists {X : Type*} (dx : X → X → ℝ) : Prop :=
  ∃(Y : Type)(dY : MetricSpace Y)(y0 : Y),@ProperSpace Y dY.toPseudoMetricSpace ∧
    ∀(o : X)(R : ℕ → ℝ),(∀i,0<R i) → Tendsto R atTop atTop →
      SequenceConverges dx (@dist Y dY.toDist) R (fun _ => o) y0

def FiniteGeometry {X : Type*} (dx : X → X → ℝ) (E : ℕ → Set X) : Prop :=
  (∀n,(E n).Finite) ∧
    Tendsto (fun n => Nat.card (E n)) atTop atTop ∧
    ∀L : ℝ,∀ᶠn : ℕ in atTop,∀x∈E n,∀y∈E n,x≠y → L≤dx x y

def SharpHilbertFamily {X : Type*} (dx : X → X → ℝ) (E : ℕ → Set X) (c C : ℝ) : Prop :=
  ∀n : ℕ,2≤n →
    HilbertLower.{u,v} dx (E n) (c*Real.log (Nat.card (E n) : ℝ)^((1 : ℝ)/4)) ∧
      ScalarUpper dx (E n) 2 (C*Real.log (Nat.card (E n) : ℝ)^((1 : ℝ)/4))

def SharpL1Family {X : Type*} (dx : X → X → ℝ) (E : ℕ → Set X) (c C : ℝ) : Prop :=
  ∀n : ℕ,2≤n →
    ScalarLower.{u} dx (E n) 1 (c*Real.log (Nat.card (E n) : ℝ)^((1 : ℝ)/4)) ∧
      ScalarUpper dx (E n) 1 (C*Real.log (Nat.card (E n) : ℝ)^((1 : ℝ)/4))

def MainExample (d : ℕ) (C : ℝ) (withL1 : Bool) : Prop :=
  ∃(g : SmoothMetric d)(dX : MetricSpace (Space d)),
    CompletePositiveMetric g dX ∧
      NoQuasiIsometricHilbert.{u,v} (@dist _ dX.toDist) ∧
      AllProperLimitsEmbed.{w} (@dist _ dX.toDist) C ∧
      FixedBasepointLimitExists (@dist _ dX.toDist) ∧
      (withL1=true → NoQuasiIsometricL1.{u} (@dist _ dX.toDist))

/-- The SAME g,dX,E binds Theorem1.1 and Theorem1.3 in each dimension. -/
def OpenAndFiniteExample (d : ℕ) (C cH CH c1 C1 : ℝ) (withL1 : Bool) : Prop :=
  ∃(g : SmoothMetric d)(dX : MetricSpace (Space d))(E : ℕ → Set (Space d)),
    CompletePositiveMetric g dX ∧
      NoQuasiIsometricHilbert.{u,v} (@dist _ dX.toDist) ∧
      AllProperLimitsEmbed.{w} (@dist _ dX.toDist) C ∧
      FixedBasepointLimitExists (@dist _ dX.toDist) ∧
      FiniteGeometry (@dist _ dX.toDist) E ∧
      SharpHilbertFamily.{u,v} (@dist _ dX.toDist) E cH CH ∧
      (withL1=true →
        NoQuasiIsometricL1.{u} (@dist _ dX.toDist) ∧ SharpL1Family.{u} (@dist _ dX.toDist) E c1 C1)

def FullMainResult : Prop :=
  ∃C : ℝ,1≤C ∧
    (∀d : ℕ,13≤d → MainExample.{u,v,w} d C false) ∧
    (∀d : ℕ,15≤d → MainExample.{u,v,w} d C true)

/-- Uniform constants precede both dimension families; all finite clauses
use the identical ambient-metric configurations of the selected examples. -/
def FullOpenAndFiniteResult : Prop :=
  ∃C cH CH c1 C1 : ℝ,1≤C ∧ 0<cH ∧ 0<CH ∧ 0<c1 ∧ 0<C1 ∧
    (∀d : ℕ,13≤d → OpenAndFiniteExample.{u,v,w} d C cH CH c1 C1 false) ∧
    (∀d : ℕ,15≤d → OpenAndFiniteExample.{u,v,w} d C cH CH c1 C1 true)

/-- The identical canonical source metric type, reusing its already named
manifold and tangent-bundle witnesses rather than extracting new anonymous ones. -/
abbrev SourceSmoothMetric (p m : ℕ) := BlowdownSubmission.SourceSmoothMetric p m

def SourceConfiguration (p m n : ℕ) : Set (Cartesian.Space p m) :=
  {q | ∃h∈LatticeData.wordBall m n,q=LatticeData.dilatedPoint p n h}

def ProfileExponent (s : ℝ≥0∞) : ℝ := max 0 (1/max 2 s.toReal-(1 : ℝ)/4)

/-- Full Proposition7.1. Original exact source presentations are quantified
universally, so metric existence is not replaced by an empty premise. -/
def FullFiniteProfileResult : Prop :=
  (∀s : ℝ≥0∞,1<s.toReal → s≠(∞ : ℝ≥0∞) →
    ∃c C : ℝ,0<c ∧ 0<C ∧ ∀(p m n : ℕ),9≤p → (m=1 ∨ m=2) → 2≤n →
      ∀(g : SourceSmoothMetric p m)(dX : MetricSpace (Cartesian.Space p m)),
        Cartesian.IsPaperMetric p m g dX →
        ScalarLower.{u} (@dist _ dX.toDist) (SourceConfiguration p m n) s
          (c*Real.log (n : ℝ)^(ProfileExponent s)) ∧
        ScalarUpper (@dist _ dX.toDist) (SourceConfiguration p m n) s
          (C*Real.log (n : ℝ)^(ProfileExponent s))) ∧
  (∃C : ℝ,0<C ∧ ∀(p n : ℕ),9≤p → 2≤n →
    ∀(g : SourceSmoothMetric p 1)(dX : MetricSpace (Cartesian.Space p 1)),
      Cartesian.IsPaperMetric p 1 g dX →
      ScalarLower.{u} (@dist _ dX.toDist) (SourceConfiguration p 1 n) 1 1 ∧
        ScalarUpper (@dist _ dX.toDist) (SourceConfiguration p 1 n) 1 C) ∧
  (∃c C : ℝ,0<c ∧ 0<C ∧ ∀(p n : ℕ),9≤p → 2≤n →
    ∀(g : SourceSmoothMetric p 2)(dX : MetricSpace (Cartesian.Space p 2)),
      Cartesian.IsPaperMetric p 2 g dX →
      ScalarLower.{u} (@dist _ dX.toDist) (SourceConfiguration p 2 n) 1
        (c*Real.log (n : ℝ)^((1 : ℝ)/4)) ∧
      ScalarUpper (@dist _ dX.toDist) (SourceConfiguration p 2 n) 1
        (C*Real.log (n : ℝ)^((1 : ℝ)/4)))

end
end RicciVerification.MainSubmission

#print axioms RicciVerification.MainSubmission.Space
#print axioms RicciVerification.MainSubmission.SmoothMetric
#print axioms RicciVerification.MainSubmission.PairBounds
#print axioms RicciVerification.MainSubmission.HilbertLower
#print axioms RicciVerification.MainSubmission.ScalarLower
#print axioms RicciVerification.MainSubmission.ScalarUpper
#print axioms RicciVerification.MainSubmission.NoQuasiIsometricHilbert
#print axioms RicciVerification.MainSubmission.NoQuasiIsometricL1
#print axioms RicciVerification.MainSubmission.CompletePositiveMetric
#print axioms RicciVerification.MainSubmission.SequenceConverges
#print axioms RicciVerification.MainSubmission.AllProperLimitsEmbed
#print axioms RicciVerification.MainSubmission.FixedBasepointLimitExists
#print axioms RicciVerification.MainSubmission.FiniteGeometry
#print axioms RicciVerification.MainSubmission.SharpHilbertFamily
#print axioms RicciVerification.MainSubmission.SharpL1Family
#print axioms RicciVerification.MainSubmission.MainExample
#print axioms RicciVerification.MainSubmission.OpenAndFiniteExample
#print axioms RicciVerification.MainSubmission.FullMainResult
#print axioms RicciVerification.MainSubmission.FullOpenAndFiniteResult
#print axioms RicciVerification.MainSubmission.SourceConfiguration
#print axioms RicciVerification.MainSubmission.ProfileExponent
#print axioms RicciVerification.MainSubmission.FullFiniteProfileResult
#print axioms RicciVerification.MainSubmission.SourceSmoothMetric
#print axioms RicciVerification.MainSubmission.pairBounds_distortion_ge_one
#print axioms RicciVerification.MainSubmission.pairBounds_distortion_nonneg
#print axioms RicciVerification.MainSubmission.realIsTopologicalAddGroup
#print axioms RicciVerification.MainSubmission.fourAtLeastTwo
#print axioms RicciVerification.MainSubmission.sixHundredAtLeastTwo
#print axioms RicciVerification.MainSubmission.realAlgebraSmulComm
