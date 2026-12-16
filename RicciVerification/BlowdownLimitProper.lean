module

public import RicciVerification.GrushinProper
public import RicciVerification.BlowdownLimitSpace
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-! Properness of the actual L2 Euclidean/Grushin target. Canonical
bilipschitz transport between L2 and maximum product metrics is reused
from pinned Mathlib, Apache-2.0. The target metric is the unchanged L2
metric; all metric closed balls are therefore genuinely compact. -/
@[expose] public section
open scoped ENNReal
namespace RicciVerification.Blowdown
noncomputable section

instance limitProper (m : ℕ) : ProperSpace (LimitSpace m) := by
  apply (WithLp.prod_antilipschitzWith_toLp (2 : ℝ≥0∞) (Horizontal m) Grushin.HalfPlane).properSpace
    (WithLp.prod_lipschitzWith_toLp (2 : ℝ≥0∞) (Horizontal m) Grushin.HalfPlane).continuous
  intro q
  exact ⟨WithLp.ofLp q,WithLp.toLp_ofLp 2 q⟩

theorem limit_closedBall_isCompact (m : ℕ) (x : LimitSpace m) (R : ℝ) :
    IsCompact (Metric.closedBall x R) := isCompact_closedBall x R

#print axioms limitProper
#print axioms limit_closedBall_isCompact
end
end RicciVerification.Blowdown