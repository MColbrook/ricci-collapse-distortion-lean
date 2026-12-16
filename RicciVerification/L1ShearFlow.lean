module

public import RicciVerification.L1ShearStateIntegral
public import RicciVerification.L1GraphRegularization

/-! Actual X action, true smoothed-cut velocity and its genuine product
integrability. Quotient representatives are used only by quotient
induction; the derivative is the actual continuous quotient velocity.
Measure invariance discharges the full time-state Fubini hypotheses. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped NNReal ContDiff ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def xAction (t : ℝ) (w : State) : State := action (heisenbergX (0 : Fin 1) t) w
@[simp] lemma xAction_apply (t : ℝ) (w : State) : xAction t w =
    (w.1,(w.2.1+(t : Circle),w.2.2+((-t*w.1 : ℝ) : Circle))) := action_x t w
@[simp] lemma xAction_zero (w : State) : xAction 0 w = w := by simp [xAction_apply]

lemma xAction_continuous : Continuous (fun p : ℝ × State => xAction p.1 p.2) := by
  have hb : Continuous (fun p : ℝ × State => p.2.1) := continuous_snd.fst
  have hx : Continuous (fun p : ℝ × State => p.2.2.1+(p.1 : Circle)) :=
    continuous_snd.snd.fst.add ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst)
  have hs : Continuous (fun p : ℝ × State => -p.1*p.2.1) := continuous_fst.neg.mul continuous_snd.fst
  have hz : Continuous (fun p : ℝ × State => p.2.2.2+((-p.1*p.2.1 : ℝ) : Circle)) :=
    continuous_snd.snd.snd.add ((AddCircle.continuous_mk' (1 : ℝ)).comp hs)
  simpa only [xAction_apply] using hb.prodMk (hx.prodMk hz)

/-- Actual smoothed regularization differentiated along the actual
source X action, with its exact negative shear sign. -/
theorem graphRegularization_x_hasDerivAt (ψ : CompactGraph) (ε : ℝ) (w : State) (t : ℝ) :
    HasDerivAt (fun s => graphRegularization (torusGraph ψ) ε (xAction s w))
      (smoothedXVelocity ψ ε (xAction t w)) t := by
  rcases w with ⟨b,x,z⟩
  refine Quotient.inductionOn' x ?_
  intro xr
  refine Quotient.inductionOn' z ?_
  intro zr
  have hd := smoothedFiber_along_shear_hasDerivAt (graphPeriodize ψ)
    ((graphPeriodize_contDiff ψ).of_le (by simp)) ε b (xr,zr) t
  convert hd using 1
  · funext s
    rw [xAction_apply]
    unfold graphRegularization
    change smoothedFiber ε (torusGraph ψ
      ((xr : Circle)+(s : Circle),(zr : Circle)+((-s*b : ℝ) : Circle))) b = _
    rw [←AddCircle.coe_add,←AddCircle.coe_add,torusGraph_coe]
    have he : zr+(-s*b) = zr-s*b := by ring
    rw [he]
    rfl
  · rw [xAction_apply]
    unfold smoothedXVelocity
    change -scaledTransitionKernel ε
      (torusGraph ψ ((xr : Circle)+(t : Circle),(zr : Circle)+((-t*b : ℝ) : Circle))) b*
      (torusIntrinsicDerivative ψ ((xr : Circle)+(t : Circle),(zr : Circle)+((-t*b : ℝ) : Circle))+
        (torusGraph ψ ((xr : Circle)+(t : Circle),(zr : Circle)+((-t*b : ℝ) : Circle))-b)*
          torusVerticalDerivative ψ ((xr : Circle)+(t : Circle),(zr : Circle)+((-t*b : ℝ) : Circle))) = _
    rw [←AddCircle.coe_add,←AddCircle.coe_add,torusGraph_coe,torusIntrinsicDerivative_coe,torusVerticalDerivative_coe]
    have he : zr+(-t*b) = zr-t*b := by ring
    rw [he]
    rfl

lemma smoothedXVelocity_along_continuous (ψ : CompactGraph) (ε : ℝ) :
    Continuous (fun p : ℝ × State => smoothedXVelocity ψ ε (xAction p.1 p.2)) :=
  (smoothedXVelocity_continuous ψ ε).comp xAction_continuous

lemma smoothedXVelocity_action_integrable (ψ : CompactGraph) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    Integrable (fun w : State => smoothedXVelocity ψ ε (xAction s w)) stateMeasure :=
  (action_measurePreserving (heisenbergX (0 : Fin 1) s)).integrable_comp_of_integrable
    (smoothedXVelocity_integrable ψ hε)

/-- Actual invariant norm integral of the true smoothed X velocity. -/
theorem smoothedXVelocity_action_norm_integral (ψ : CompactGraph) (ε s : ℝ) :
    (∫ w : State, ‖smoothedXVelocity ψ ε (xAction s w)‖ ∂stateMeasure) =
      ∫ w : State, ‖smoothedXVelocity ψ ε w‖ ∂stateMeasure := by
  have hmp : MeasurePreserving (actionMeasurableEquiv (heisenbergX (0 : Fin 1) s)) stateMeasure stateMeasure :=
    action_measurePreserving _
  have he (w : State) : actionMeasurableEquiv (heisenbergX (0 : Fin 1) s) w = xAction s w := rfl
  simpa only [he] using hmp.integral_comp' (fun w : State => ‖smoothedXVelocity ψ ε w‖)

/-- True product integrability needed by the actual flow-curve Fubini
step. It follows from actual continuity, genuine measure invariance and
the already proved actual state-space integrability. -/
theorem smoothedXVelocity_time_state_integrable (ψ : CompactGraph) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Integrable (fun p : State × ℝ => smoothedXVelocity ψ ε (xAction p.2 p.1))
      (stateMeasure.prod (volume.restrict (Ioc (0 : ℝ) t))) := by
  have hm : AEStronglyMeasurable
      (fun p : ℝ × State => smoothedXVelocity ψ ε (xAction p.1 p.2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod stateMeasure) :=
    (smoothedXVelocity_along_continuous ψ ε).aestronglyMeasurable
  have hi : Integrable
      (fun p : ℝ × State => smoothedXVelocity ψ ε (xAction p.1 p.2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod stateMeasure) := by
    apply (integrable_prod_iff (μ := volume.restrict (Ioc (0 : ℝ) t))
      (ν := stateMeasure) hm).2
    constructor
    · exact Filter.Eventually.of_forall (smoothedXVelocity_action_integrable ψ hε)
    · have he : (fun s : ℝ => ∫ w : State, ‖smoothedXVelocity ψ ε (xAction s w)‖ ∂stateMeasure) =
          fun _ => ∫ w : State, ‖smoothedXVelocity ψ ε w‖ ∂stateMeasure := by
        funext s
        exact smoothedXVelocity_action_norm_integral ψ ε s
      rw [he]
      exact integrable_const _
  exact hi.swap

#print axioms xAction_continuous
#print axioms graphRegularization_x_hasDerivAt
#print axioms smoothedXVelocity_action_norm_integral
#print axioms smoothedXVelocity_time_state_integrable

end
end RicciVerification.L1Endpoint
