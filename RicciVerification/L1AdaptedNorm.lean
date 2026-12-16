module

public import RicciVerification.L1IntrinsicDerivative

/-! Actual operator-norm control from the source intrinsic and vertical
partials. This is an elementary change of basis for the genuine field
(1,-ψ), followed by the canonical mean value theorem. The hypotheses are
pointwise actual derivatives, not a prescribed metric or graph energy. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open scoped NNReal
namespace RicciVerification.L1Endpoint
noncomputable section

lemma graph_derivative_decomposition (ψ f : ℝ × ℝ → ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ f q v = v.1*graphIntrinsicDerivative ψ f q+
      (v.2+ψ q*v.1)*graphVerticalDerivative f q := by
  have hv : v = v.1 • intrinsicField ψ q+(v.2+ψ q*v.1) • ((0,1) : ℝ × ℝ) := by
    apply Prod.ext
    · change v.1 = v.1*1+(v.2+ψ q*v.1)*0
      ring
    · change v.2 = v.1*(-ψ q)+(v.2+ψ q*v.1)*1
      ring
  conv_lhs => rw [hv]
  simp only [map_add,map_smul,smul_eq_mul,graphIntrinsicDerivative,graphVerticalDerivative]

/-- Genuine norm of the actual total Frechet derivative. -/
theorem graph_fderiv_norm_bound (ψ f : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    {B I Z : ℝ} (hB : 0 ≤ B) (hI : 0 ≤ I) (hZ : 0 ≤ Z)
    (hb : |ψ q| ≤ B) (hi : |graphIntrinsicDerivative ψ f q| ≤ I)
    (hz : |graphVerticalDerivative f q| ≤ Z) :
    ‖fderiv ℝ f q‖ ≤ I+(1+B)*Z := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hx : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hvz : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have hc : |v.2+ψ q*v.1| ≤ (1+B)*‖v‖ := by
    calc
      _ ≤ |v.2|+|ψ q*v.1| := abs_add_le _ _
      _ = |v.2|+|ψ q| * |v.1| := by rw [abs_mul]
      _ ≤ ‖v‖+B*‖v‖ := add_le_add hvz (mul_le_mul hb hx (abs_nonneg _) hB)
      _ = (1+B)*‖v‖ := by ring
  rw [Real.norm_eq_abs,graph_derivative_decomposition]
  calc
    _ ≤ |v.1*graphIntrinsicDerivative ψ f q|+
        |(v.2+ψ q*v.1)*graphVerticalDerivative f q| := abs_add_le _ _
    _ = |v.1| * |graphIntrinsicDerivative ψ f q|+
        |v.2+ψ q*v.1| * |graphVerticalDerivative f q| := by rw [abs_mul,abs_mul]
    _ ≤ ‖v‖*I+((1+B)*‖v‖)*Z :=
      add_le_add (mul_le_mul hx hi (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hc hz (abs_nonneg _) (by positivity))
    _ = (I+(1+B)*Z)*‖v‖ := by ring

/-- A proved actual derivative bound supplies a quantitative global
Lipschitz witness for the same graph by Mathlib's mean value theorem. -/
theorem graph_lipschitz_of_fderiv_bound (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (K : ℝ≥0) (hK : ∀ q, ‖fderiv ℝ f q‖ ≤ (K : ℝ)) : LipschitzWith K f := by
  apply lipschitzWith_of_nnNorm_fderiv_le hf
  intro q
  exact_mod_cast hK q

#print axioms graph_derivative_decomposition
#print axioms graph_fderiv_norm_bound
#print axioms graph_lipschitz_of_fderiv_bound

end
end RicciVerification.L1Endpoint
