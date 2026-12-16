module

public import RicciVerification.GrushinRoundSolidLimit
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! The ACTUAL uniform limit satisfies its coupled refinement equation.
The equation is proved by quantitative convergence, not assumed as an
infinite construction principle. Exact finite leaf agreement and the
chosen-cell recursive equation follow. Equations for another cell at a
shared seam, continuity and global metric bounds remain separate. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidRefine_limit_tendsto (k : Bool) (q : roundSolidCylinder) :
    Tendsto (fun n : ℕ => roundSolidRefine (roundSolidApprox n) k q) atTop
      (𝓝 (roundSolidRefine roundSolidLimit k q)) := by
  have hp : Tendsto (fun n : ℕ => (1/7 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hg : Tendsto (fun n : ℕ => ((49/3 : ℝ)*(1/7 : ℝ)^n)/7) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using ((tendsto_const_nhds.mul hp).div_const (7 : ℝ))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hg
  intro n
  exact roundSolidRefine_uniform_contraction (by positivity)
    (fun b p => roundSolidLimit_uniform_tail n b p) k q

 theorem roundSolidLimit_fixed (k : Bool) (q : roundSolidCylinder) :
    roundSolidLimit k q=roundSolidRefine roundSolidLimit k q := by
  have h : Tendsto (fun n : ℕ => roundSolidRefine (roundSolidApprox n) k q) atTop
      (𝓝 (roundSolidLimit k q)) := by
    simpa only [Function.comp_def,roundSolidApprox_succ] using
      (roundSolidLimit_tendsto k q).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h (roundSolidRefine_limit_tendsto k q)

 theorem roundSolidLimit_leaf (k : Bool) (q : roundSolidCylinder)
    (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖) :
    roundSolidLimit k q=roundPrototypeShell k (roundSolidAsAnnulus q hr) := by
  rw [roundSolidLimit_fixed,roundSolidRefine_leaf roundSolidLimit k q hr]

 theorem roundSolidLimit_inner (k : Bool) (q : roundSolidCylinder)
    (hr : ‖crossCoordinates (q : UnitSpace)‖<(1/49 : ℝ)) :
    roundSolidLimit k q=
      roundPrototypeChild k (roundHeightCell (roundSolidLevel q))
        (if roundPrototypeStraight k (roundHeightCell (roundSolidLevel q)) then
          quarterInput (roundPrototypeTwist k (roundHeightCell (roundSolidLevel q)))
            (roundSolidLimit false (roundSolidChildPreimage q hr.le))
         else roundSolidLimit true (quarterRoundSolidHomeomorph (roundPrototypeTwist k (roundHeightCell (roundSolidLevel q)))
            (roundSolidChildPreimage q hr.le))) := by
  rw [roundSolidLimit_fixed,roundSolidRefine_inner roundSolidLimit k q hr]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidRefine_limit_tendsto
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_fixed
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_inner
