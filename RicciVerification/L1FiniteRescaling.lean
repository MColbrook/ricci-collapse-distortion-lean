module

public import RicciVerification.L1FiniteScale
public import RicciVerification.L1DilationCover

/-! Concrete dilation of the full actual word-ball central magnitude
range [1,4n²] into the source graph's covered insertion range. The scale
is explicit and positive, and the same alpha controls both endpoints. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace RicciVerification.L1Endpoint
noncomputable section

def endpointScale (n : ℕ) : ℝ := 1/(10*(endpointAlpha n : ℝ)*(n : ℝ))

lemma endpointScale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < endpointScale n := by
  have ha : (0 : ℝ) < endpointAlpha n := by exact_mod_cast (show 0 < endpointAlpha n by have := endpointAlpha_ge_two n;omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold endpointScale
  positivity

lemma endpointScale_cancel {n : ℕ} (hn : 2 ≤ n) :
    (endpointAlpha n : ℝ)^2*endpointScale n^2 = 1/(100*(n : ℝ)^2) := by
  have ha : (0 : ℝ) < endpointAlpha n := by exact_mod_cast (show 0 < endpointAlpha n by have := endpointAlpha_ge_two n;omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold endpointScale
  field_simp [ha.ne',hn0.ne'] <;> ring

/-- The actual rescaling places every possible nonzero word-ball central
magnitude in the genuine finite-net coverage interval. -/
theorem endpointScale_covers_central_range {n ρ : ℕ} (hn : 2 ≤ n) (hρ : 2 ≤ ρ)
    {q : ℝ} (hq1 : 1 ≤ q) (hqN : q ≤ 4*(n : ℝ)^2) :
    0 < endpointScale n^2*q ∧
      (endpointAlpha n : ℝ)^2*(endpointScale n^2*q) ≤ (2/5 : ℝ) ∧
      (2/5 : ℝ)/((ρ : ℝ)^2)^(endpointAlpha n^4) <
        (endpointAlpha n : ℝ)^2*(endpointScale n^2*q) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr0 : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have hσ := endpointScale_pos hn
  have hden : 0 < 100*(n : ℝ)^2 := by positivity
  have hR : 0 < ((ρ : ℝ)^2)^(endpointAlpha n^4) := by positivity
  have hc : (endpointAlpha n : ℝ)^2*(endpointScale n^2*q) = q/(100*(n : ℝ)^2) := by
    rw [←mul_assoc,endpointScale_cancel hn]
    ring
  refine ⟨mul_pos (sq_pos_of_pos hσ) (by linarith),?_,?_⟩
  · rw [hc]
    apply (div_le_iff₀ hden).2
    nlinarith only [hqN,sq_nonneg (n : ℝ)]
  · rw [hc]
    have hlo : (2/5 : ℝ)/((ρ : ℝ)^2)^(endpointAlpha n^4) < 1/(100*(n : ℝ)^2) := by
      apply (div_lt_div_iff₀ hR hden).2
      have hh := endpointAlpha_central_range hn hρ
      nlinarith only [hh]
    exact hlo.trans_le ((div_le_div_iff_of_pos_right hden).2 hq1)

lemma endpointScale_sqrt_abs {n : ℕ} (hn : 2 ≤ n) (z : ℝ) :
    Real.sqrt |endpointScale n^2*z| = endpointScale n*Real.sqrt |z| := by
  have hσ := endpointScale_pos hn
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
    abs_of_pos hσ]

#print axioms endpointScale_pos
#print axioms endpointScale_covers_central_range
#print axioms endpointScale_sqrt_abs

end
end RicciVerification.L1Endpoint
