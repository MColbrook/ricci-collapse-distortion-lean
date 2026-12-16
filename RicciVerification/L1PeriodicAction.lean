module

public import RicciVerification.Heisenberg
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp

/-! Actual periodic-graph action for the constructive m=1,L1 endpoint.
The fundamental coordinates are (b,x,c), with x,c modulo1 and c=z-x*y
in the paper's asymmetric law z+z'+x*y'. This is the A\H construction
in Naor--Young, Foliated corona decompositions, Section3.1, expressed in
our exact source coordinates. Reuse: Mathlib additive-circle Haar measure
and MeasurePreserving.skew_product (Apache-2.0). No endpoint estimate or
existence of a special graph is assumed or asserted in this module. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory
namespace RicciVerification.L1Endpoint
noncomputable section

abbrev Circle := AddCircle (1 : ℝ)
abbrev State := ℝ × (Circle × Circle)
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def stateMeasure : Measure State :=
  (volume : Measure ℝ).prod ((volume : Measure Circle).prod (volume : Measure Circle))

instance : SigmaFinite stateMeasure := by unfold stateMeasure; infer_instance

/-- Genuine right action of the source Heisenberg law on the periodic
fundamental domain. The y coordinate is real, while x and z-x*y are periodic. -/
def action (g : HeisenbergPoint 1) (w : State) : State :=
  (w.1+g.y 0,
    (w.2.1+(g.x 0 : Circle),
      w.2.2+((g.z-g.x 0*w.1-g.x 0*g.y 0 : ℝ) : Circle)))

lemma action_identity (w : State) : action (heisenbergIdentity 1) w = w := by
  rcases w with ⟨b,x,c⟩
  simp [action,heisenbergIdentity]

lemma action_mul (g h : HeisenbergPoint 1) (w : State) :
    action (heisenbergMul g h) w = action h (action g w) := by
  apply Prod.ext
  · simp only [action,heisenbergMul]
    ring
  · apply Prod.ext
    · simp [action,heisenbergMul,AddCircle.coe_add,add_assoc]
    · have he : g.z+h.z+g.x 0*h.y 0-(g.x 0+h.x 0)*w.1-
          (g.x 0+h.x 0)*(g.y 0+h.y 0) =
          (g.z-g.x 0*w.1-g.x 0*g.y 0)+
            (h.z-h.x 0*(w.1+g.y 0)-h.x 0*h.y 0) := by ring
      simpa only [action,heisenbergMul,Fin.sum_univ_one,AddCircle.coe_add,add_assoc] using
        congrArg (fun t : ℝ => w.2.2+(t : Circle)) he

lemma action_inv_cancel (g : HeisenbergPoint 1) (w : State) :
    action (heisenbergInv g) (action g w) = w := by
  rw [← action_mul,heisenbergMul_inv,action_identity]

lemma action_inv_cancel' (g : HeisenbergPoint 1) (w : State) :
    action g (action (heisenbergInv g) w) = w := by
  rw [← action_mul,heisenbergInv_mul,action_identity]

def actionEquiv (g : HeisenbergPoint 1) : State ≃ State where
  toFun := action g
  invFun := action (heisenbergInv g)
  left_inv := action_inv_cancel g
  right_inv := action_inv_cancel' g

lemma continuous_action (g : HeisenbergPoint 1) : Continuous (action g) := by
  have hb : Continuous (fun w : State => w.1+g.y 0) := by fun_prop
  have hx : Continuous (fun w : State => w.2.1+(g.x 0 : Circle)) := by fun_prop
  have hs : Continuous (fun w : State => g.z-g.x 0*w.1-g.x 0*g.y 0) := by fun_prop
  have hq : Continuous (fun w : State => ((g.z-g.x 0*w.1-g.x 0*g.y 0 : ℝ) : Circle)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp hs
  have hc : Continuous (fun w : State =>
      w.2.2+((g.z-g.x 0*w.1-g.x 0*g.y 0 : ℝ) : Circle)) := continuous_snd.snd.add hq
  exact hb.prodMk (hx.prodMk hc)

def actionMeasurableEquiv (g : HeisenbergPoint 1) : State ≃ᵐ State :=
  ⟨actionEquiv g,(continuous_action g).measurable,(continuous_action (heisenbergInv g)).measurable⟩

/-- Actual invariant fundamental-domain measure, proved by the canonical
Haar translations and a genuine measurable skew product. -/
theorem action_measurePreserving (g : HeisenbergPoint 1) :
    MeasurePreserving (action g) stateMeasure stateMeasure := by
  let shift (b : ℝ) (q : Circle × Circle) : Circle × Circle :=
    (q.1+(g.x 0 : Circle),q.2+((g.z-g.x 0*b-g.x 0*g.y 0 : ℝ) : Circle))
  have hfiber (b : ℝ) : MeasurePreserving (shift b)
      ((volume : Measure Circle).prod (volume : Measure Circle))
      ((volume : Measure Circle).prod (volume : Measure Circle)) := by
    change MeasurePreserving (Prod.map (fun x : Circle => x+(g.x 0 : Circle))
      (fun c : Circle => c+((g.z-g.x 0*b-g.x 0*g.y 0 : ℝ) : Circle))) _ _
    exact (measurePreserving_add_right (volume : Measure Circle) (g.x 0 : Circle)).prod
      (measurePreserving_add_right (volume : Measure Circle)
        ((g.z-g.x 0*b-g.x 0*g.y 0 : ℝ) : Circle))
  have hsm : Measurable (Function.uncurry shift) := by
    change Measurable (fun w : State => (action g w).2)
    exact (continuous_action g).snd.measurable
  have hp := (measurePreserving_add_right (volume : Measure ℝ) (g.y 0)).skew_product
    hsm (Filter.Eventually.of_forall fun b => (hfiber b).map_eq)
  exact hp

@[simp] lemma action_central (t : ℝ) (w : State) :
    action (heisenbergZ 1 t) w = (w.1,(w.2.1,w.2.2+(t : Circle))) := by
  simp [action,heisenbergZ]

@[simp] lemma action_y (t : ℝ) (w : State) :
    action (heisenbergY (0 : Fin 1) t) w = (w.1+t,(w.2.1,w.2.2)) := by
  simp [action,heisenbergY]

@[simp] lemma action_x (t : ℝ) (w : State) :
    action (heisenbergX (0 : Fin 1) t) w =
      (w.1,(w.2.1+(t : Circle),w.2.2+((-t*w.1 : ℝ) : Circle))) := by
  simp [action,heisenbergX,neg_mul]

#print axioms action_mul
#print axioms actionMeasurableEquiv
#print axioms action_measurePreserving

end
end RicciVerification.L1Endpoint
