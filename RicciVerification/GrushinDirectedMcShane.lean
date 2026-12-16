module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith

/-! A real McShane extension for a directed triangle cost.
The conditional-infimum proof adapts canonical Mathlib LipschitzOnWith.extend_real
(Rohan Mitta, Kevin Buzzard, Alistair Tucker, Johannes Hoelzl and Yury Kudryashov,
Apache-2.0). No symmetry of the cost is assumed. The actual geometric cost and
its data compatibility are separate obligations, not axioms of an application. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} {S : Set E} [Nonempty S]

def directedMcShane (c : E→E→ℝ) (K : NNReal) (f : S→ℝ) (q : E) : ℝ :=
  iInf (fun p : S => f p+(K : ℝ)*c q p)

 theorem directedMcShane_bddBelow (c : E→E→ℝ) (K : NNReal) (f : S→ℝ)
    (htri : ∀x y z,c x z≤c x y+c y z)
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*c x y) (q : E) :
    BddBelow (range (fun p : S => f p+(K : ℝ)*c q p)) := by
  let p0 : S := Classical.choice inferInstance
  refine ⟨f p0-(K : ℝ)*c p0 q,?_⟩
  rintro w ⟨p,rfl⟩
  have h := hf p0 p
  have ht := mul_le_mul_of_nonneg_left (htri p0 q p) K.coe_nonneg
  linarith

 theorem directedMcShane_le (c : E→E→ℝ) (K : NNReal) (f : S→ℝ)
    (htri : ∀x y z,c x z≤c x y+c y z)
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*c x y) (q : E) (p : S) :
    directedMcShane c K f q≤f p+(K : ℝ)*c q p :=
  ciInf_le (directedMcShane_bddBelow c K f htri hf q) p

 theorem directedMcShane_on (c : E→E→ℝ) (K : NNReal) (f : S→ℝ)
    (hself : ∀x,c x x=0) (htri : ∀x y z,c x z≤c x y+c y z)
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*c x y) (p : S) :
    directedMcShane c K f p=f p := by
  apply le_antisymm
  · simpa only [hself,mul_zero,add_zero] using directedMcShane_le c K f htri hf p p
  · apply le_ciInf
    intro q
    have h := hf p q
    linarith

 theorem directedMcShane_directed (c : E→E→ℝ) (K : NNReal) (f : S→ℝ)
    (htri : ∀x y z,c x z≤c x y+c y z)
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*c x y) (x y : E) :
    directedMcShane c K f x-directedMcShane c K f y≤(K : ℝ)*c x y := by
  have h : directedMcShane c K f x-(K : ℝ)*c x y≤directedMcShane c K f y := by
    apply le_ciInf
    intro p
    have h0 := directedMcShane_le c K f htri hf x p
    have ht := mul_le_mul_of_nonneg_left (htri x y p) K.coe_nonneg
    linarith
  linarith

/-- Pointwise order of the costs in the query argument transfers to the extension. -/
theorem directedMcShane_mono_cost (c : E→E→ℝ) (K : NNReal) (f : S→ℝ)
    (htri : ∀x y z,c x z≤c x y+c y z)
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*c x y) {x y : E}
    (hxy : ∀p : S,c x p≤c y p) : directedMcShane c K f x≤directedMcShane c K f y := by
  apply le_ciInf
  intro p
  have h0 := directedMcShane_le c K f htri hf x p
  have ht := mul_le_mul_of_nonneg_left (hxy p) K.coe_nonneg
  linarith

 theorem directedMcShane_lipschitz [PseudoMetricSpace E]
    (c : E→E→ℝ) (K M : NNReal) (f : S→ℝ)
    (htri : ∀x y z,c x z≤c x y+c y z)
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*c x y)
    (hcost : ∀x y,c x y≤(M : ℝ)*dist x y) :
    LipschitzWith (K*M) (directedMcShane c K f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  simp only [NNReal.coe_mul]
  apply abs_le.mpr
  have hxy := directedMcShane_directed c K f htri hf x y
  have hyx := directedMcShane_directed c K f htri hf y x
  have hcxy := mul_le_mul_of_nonneg_left (hcost x y) K.coe_nonneg
  have hcyx := mul_le_mul_of_nonneg_left (hcost y x) K.coe_nonneg
  rw [dist_comm y x] at hcyx
  constructor <;> nlinarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.directedMcShane_bddBelow
#print axioms RicciVerification.Grushin.Wu.directedMcShane_le
#print axioms RicciVerification.Grushin.Wu.directedMcShane_on
#print axioms RicciVerification.Grushin.Wu.directedMcShane_directed
#print axioms RicciVerification.Grushin.Wu.directedMcShane_mono_cost
#print axioms RicciVerification.Grushin.Wu.directedMcShane_lipschitz
