module

public import RicciVerification.L1DiscreteCoarea
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-! Finite-cut to scalar transfer of the Naor--Young inequality, using the
actual finite-cut coarea and the canonical Euclidean triangle inequality.
This is the discrete scalar reduction in Naor--Young, Lemma 28, with every
finite truncation and arbitrary nonnegative vertical weights. The cut
inequality is an explicit premise of this reduction, NOT a proved NY
perimeter estimate or an axiom. No m=2 endpoint is claimed here. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

variable {X T : Type*} [DecidableEq X] [Fintype T]

def edgeVariation (E : Finset (X × X)) (f : X → ℝ) : ℝ :=
  ∑ e ∈ E, |f e.2-f e.1|

def finiteVerticalVector (w : T → ℝ) (E : T → Finset (X × X)) (f : X → ℝ) :
    EuclideanSpace ℝ T :=
  WithLp.toLp 2 fun t => Real.sqrt (w t) * edgeVariation (E t) f

lemma edgeVariation_nonneg (E : Finset (X × X)) (f : X → ℝ) :
    0 ≤ edgeVariation E f := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The norm is exactly the square-root weighted vertical expression;
this equation also covers the empty family and zero weights. -/
theorem finiteVerticalVector_norm_sq (w : T → ℝ) (E : T → Finset (X × X))
    (f : X → ℝ) (hw : ∀ t, 0 ≤ w t) :
    ‖finiteVerticalVector w E f‖^2 = ∑ t, w t * (edgeVariation (E t) f)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [finiteVerticalVector,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt (hw t)]

/-- Genuine finite-cut to scalar reduction, with a single constant and
no loss depending on the number of scales, vertices or distinct values.
The unresolved uniform NY cut estimate remains the explicit hypothesis. -/
theorem cut_bound_implies_scalar_bound (w : T → ℝ) (E : T → Finset (X × X))
    (H : Finset (X × X)) (C : ℝ)
    (hcut : ∀ A : Finset X,
      ‖finiteVerticalVector w E (cutIndicator A)‖ ≤ C * edgeVariation H (cutIndicator A))
    {f : X → ℝ} (hfin : f.HasFiniteSupport) :
    ‖finiteVerticalVector w E f‖ ≤ C * edgeVariation H f := by
  classical
  obtain ⟨I,c,A,hc,he⟩ := signed_finite_edge_coarea hfin
  have henergy (S : Finset (X × X)) :
      edgeVariation S f = ∑ i ∈ I, c i * edgeVariation S (cutIndicator (A i)) :=
    he S Prod.fst Prod.snd
  have hv : finiteVerticalVector w E f =
      ∑ i ∈ I, c i • finiteVerticalVector w E (cutIndicator (A i)) := by
    apply PiLp.ext
    intro t
    simp only [finiteVerticalVector,WithLp.ofLp_sum,Finset.sum_apply,
      PiLp.smul_apply,PiLp.toLp_apply,smul_eq_mul]
    rw [henergy (E t),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    ‖finiteVerticalVector w E f‖ =
        ‖∑ i ∈ I, c i • finiteVerticalVector w E (cutIndicator (A i))‖ := congrArg norm hv
    _ ≤ ∑ i ∈ I, ‖c i • finiteVerticalVector w E (cutIndicator (A i))‖ := norm_sum_le _ _
    _ = ∑ i ∈ I, c i * ‖finiteVerticalVector w E (cutIndicator (A i))‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul,Real.norm_of_nonneg (hc i hi)]
    _ ≤ ∑ i ∈ I, c i * (C * edgeVariation H (cutIndicator (A i))) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hcut (A i)) (hc i hi)
    _ = C * edgeVariation H f := by
      rw [henergy H,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

#print axioms finiteVerticalVector_norm_sq
#print axioms cut_bound_implies_scalar_bound

end
end RicciVerification.L1Perimeter
