module

public import RicciVerification.MainSubmissionData

/-! Canonical statement data for full Proposition 4.1 and Corollary 7.2.

Author: source_inventory Codex AI, excluded from independent review of these
new bodies. Prior source/NY/CK/corona, finite-obstruction, phase, geometry,
metric and statement-planning contributions are disclosed. Existing source
data and the original pinned Lean/Mathlib/Tau Ceti definitions retain their
recorded authorship and Apache 2.0 notices.

This module imports canonical statement data only. In particular it imports
no Banach/L1 endpoint, finite-distortion or snowflake proof supplier.
SourceSmoothMetric, SourceConfiguration, PairBounds and the literal
unit-SPHERE power-modulus predicate are reused, not replaced by alternate
norms, abstract distortion conclusions or metric-comparison assumptions.

For the Banach branch, one positive c(q,kappa) precedes ALL source parameters,
compatible exact metric realizations and real Banach targets. Completeness
and the original unit-sphere power-modulus condition are explicit. The
m=2 L1 branch has one positive absolute constant before all source data and
arbitrary measures, without sigma-finiteness.

The snowflake conclusion fixes two positive absolute constants before all
source parameters, exponents, real/complex Hilbert targets and arbitrary-
measure L1 targets. Distances are those of the SAME supplied exact source
metric, raised to alpha in [1/2,1). Every map retains one common positive
pair scale. D>=1 is the standard distortion domain.

These concrete proposition definitions are not themselves proofs of the
source conclusions or of metric existence. Actual source metric existence,
the constructive Assouad embedding and the analytic lower suppliers remain
separately proved results. No global instance or custom axiom is introduced.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open MeasureTheory
open scoped ContDiff Manifold ENNReal
universe u v w

namespace RicciVerification.ObstructionSubmission
noncomputable section
attribute [local instance] BlowdownSubmission.realContinuousAdd
  BlowdownSubmission.realSmulComm BlowdownSubmission.realContinuousConstSMul
  BlowdownSubmission.twoAtLeastTwo BlowdownSubmission.threeAtLeastTwo
  BlowdownSubmission.successorNeZero
  MainSubmission.fourAtLeastTwo MainSubmission.sixHundredAtLeastTwo
attribute [local instance 20000] MainSubmission.realIsTopologicalAddGroup MainSubmission.realAlgebraSmulComm
open MainSubmission

/-- The full finite lower obstruction: original real Banach sphere modulus
and the unconditional arbitrary-measure L1 endpoint for m=2. -/
def FullLowerDistortionResult : Prop :=
  (∀q kappa : ℝ,2≤q → q<4 → 0<kappa →
    ∃c : ℝ,0<c ∧ ∀(p m n : ℕ),9≤p → (m=1 ∨ m=2) → 2≤n →
      ∀(g : SourceSmoothMetric p m)(d : MetricSpace (Cartesian.Space p m)),
        Cartesian.IsPaperMetric p m g d →
      ∀(E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
        BanachSubmission.HasSpherePowerModulus E q kappa →
      ∀(f : SourceConfiguration p m n → E)(D a : ℝ),1≤D → 0<a →
        PairBounds (@dist _ d.toDist) (SourceConfiguration p m n) f D a →
          c*Real.log (n : ℝ)^(1/q-1/4)≤D) ∧
  (∃c : ℝ,0<c ∧ ∀(p n : ℕ),9≤p → 2≤n →
    ∀(g : SourceSmoothMetric p 2)(d : MetricSpace (Cartesian.Space p 2)),
      Cartesian.IsPaperMetric p 2 g d →
    ∀(Ω : Type v) [MeasurableSpace Ω] (mu : Measure Ω)
      (f : SourceConfiguration p 2 n → Lp ℝ 1 mu)(D a : ℝ),1≤D → 0<a →
      PairBounds (@dist _ d.toDist) (SourceConfiguration p 2 n) f D a →
        c*Real.log (n : ℝ)^((1 : ℝ)/4)≤D)

/-- The full displayed snowflake lower conclusion, with the genuine supplied
source metric and no analytic/lower-bound conclusion among its premises. -/
def FullSnowflakeResult : Prop :=
  ∃cH cL : ℝ,0<cH ∧ 0<cL ∧
    (∀(p m : ℕ),9≤p → (m=1 ∨ m=2) →
      ∀(g : SourceSmoothMetric p m)(d : MetricSpace (Cartesian.Space p m)),
        Cartesian.IsPaperMetric p m g d →
      ∀alpha : ℝ,1/2≤alpha → alpha<1 →
      ∀(K : Type u)(H : Type v) [RCLike K] [NormedAddCommGroup H] [InnerProductSpace K H]
        (f : Cartesian.Space p m → H)(D a : ℝ),1≤D → 0<a →
        (∀x y,a*(@dist (Cartesian.Space p m) d.toDist x y)^alpha≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a*(@dist (Cartesian.Space p m) d.toDist x y)^alpha) →
        cH*(1-alpha)^(-(1 : ℝ)/4)≤D) ∧
    (∀p : ℕ,9≤p →
      ∀(g : SourceSmoothMetric p 2)(d : MetricSpace (Cartesian.Space p 2)),
        Cartesian.IsPaperMetric p 2 g d →
      ∀alpha : ℝ,1/2≤alpha → alpha<1 →
      ∀(Ω : Type w) [MeasurableSpace Ω] (mu : Measure Ω)
        (f : Cartesian.Space p 2 → Lp ℝ 1 mu)(D a : ℝ),1≤D → 0<a →
        (∀x y,a*(@dist (Cartesian.Space p 2) d.toDist x y)^alpha≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a*(@dist (Cartesian.Space p 2) d.toDist x y)^alpha) →
        cL*(1-alpha)^(-(1 : ℝ)/4)≤D)

end
end RicciVerification.ObstructionSubmission

#print axioms RicciVerification.ObstructionSubmission.FullLowerDistortionResult
#print axioms RicciVerification.ObstructionSubmission.FullSnowflakeResult
