module

public import TauCeti.Analysis.Normed.Lp.Reindex
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted Hardy tools for the actual discrete fractional central energy.
The geometric lp prefix/tail bounds are reused with attribution from Tau
Ceti `Analysis.Normed.Lp.Reindex` (Apache 2.0, Tau Ceti contributors).
The recurrence comparison is proved, including its vanishing boundary term. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset Filter
open scoped ENNReal Topology
namespace RicciVerification.BanachVertical
noncomputable section

def dyadicDecay : ℝ := (Real.sqrt 2)⁻¹

def dyadicHardyConstant : ℝ := (1 - dyadicDecay)⁻¹

lemma dyadicDecay_pos : 0 < dyadicDecay := by
  unfold dyadicDecay
  positivity

lemma dyadicDecay_lt_one : dyadicDecay < 1 := by
  have hs : 1 < Real.sqrt 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  unfold dyadicDecay
  exact (inv_lt_one₀ (by positivity : (0 : ℝ) < Real.sqrt 2)).mpr hs

lemma dyadicDecay_sq : dyadicDecay^2 = (1 / 2 : ℝ) := by
  unfold dyadicDecay
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma dyadicHardyConstant_pos : 0 < dyadicHardyConstant := by
  unfold dyadicHardyConstant
  exact inv_pos.mpr (sub_pos.mpr dyadicDecay_lt_one)

/-- The diagonal-including geometric prefix operator on actual real lp. -/
theorem exists_geometric_prefix {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : lp (fun _ : ℕ => ℝ) p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ g : lp (fun _ : ℕ => ℝ) p,
      (∀ j, g j = f j + ∑ k ∈ range j, r^(j - k) * f k) ∧
      ‖g‖ ≤ (1 - r)⁻¹ * ‖f‖ := by
  obtain ⟨g, hg, hgn⟩ := lp.exists_forall_eq_sum_pow_smul_and_norm_le f hr0 hr1
  refine ⟨f + g, fun j => ?_, ?_⟩
  · simp only [lp.coeFn_add, Pi.add_apply, hg, smul_eq_mul]
  · calc
      ‖f + g‖ ≤ ‖f‖ + ‖g‖ := norm_add_le _ _
      _ ≤ ‖f‖ + r * (1 - r)⁻¹ * ‖f‖ := add_le_add le_rfl hgn
      _ = (1 - r)⁻¹ * ‖f‖ := by
        have hr : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
        field_simp
        <;> ring

/-- Pointwise domination by an actual nonnegative lp sequence gives an
actual lp element and a norm bound, without a summability assumption on
the dominated sequence. -/
theorem exists_lp_of_nonneg_dom {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (g : lp (fun _ : ℕ => ℝ) p)
    (hg : ∀ j, 0 ≤ g j) {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ j, a j ≤ K * g j) :
    ∃ f : lp (fun _ : ℕ => ℝ) p, (∀ j, f j = a j) ∧ ‖f‖ ≤ K * ‖g‖ := by
  have hnorm (j : ℕ) : ‖a j‖ ≤ ‖(K • g) j‖ := by
    rw [Real.norm_of_nonneg (ha j), lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg hK (hg j))]
    exact hbound j
  let f : lp (fun _ : ℕ => ℝ) p := ⟨a, (lp.memℓp (K • g)).mono' hnorm⟩
  refine ⟨f, fun j => rfl, ?_⟩
  calc
    ‖f‖ ≤ ‖K • g‖ := lp.norm_mono (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hnorm
    _ = K * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg hK]

/-- A bounded genuine scalar recurrence is dominated by its actual
geometric tail series. The boundary term is shown to tend to zero. -/
theorem bounded_recurrence_le_sum {a s : ℕ → ℝ} {r M : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hstep : ∀ j, a j ≤ r * a (j + 1) + s j)
    (hbound : ∀ j, a j ≤ M) (j : ℕ) {T : ℝ}
    (hT : HasSum (fun k : ℕ => r^k * s (j + k)) T) : a j ≤ T := by
  have hiter (n : ℕ) : a j ≤ r^n * a (j + n) + ∑ k ∈ range n, r^k * s (j + k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        a j ≤ r^n * a (j + n) + ∑ k ∈ range n, r^k * s (j + k) := ih
        _ ≤ r^n * (r * a (j + n + 1) + s (j + n)) +
            ∑ k ∈ range n, r^k * s (j + k) :=
          add_le_add (mul_le_mul_of_nonneg_left (hstep (j + n)) (pow_nonneg hr0 n)) le_rfl
        _ = r^(n + 1) * a (j + (n + 1)) + ∑ k ∈ range (n + 1), r^k * s (j + k) := by
          rw [sum_range_succ, pow_succ]
          simp only [Nat.add_assoc]
          ring
  have hfinal (n : ℕ) : a j ≤ r^n * M + ∑ k ∈ range n, r^k * s (j + k) :=
    (hiter n).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hbound (j + n)) (pow_nonneg hr0 n)) le_rfl)
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const M).add hT.tendsto_sum_nat
  simp only [zero_mul, zero_add] at hlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hfinal)

#print axioms dyadicDecay_sq
#print axioms exists_geometric_prefix
#print axioms exists_lp_of_nonneg_dom
#print axioms bounded_recurrence_le_sum

end
end RicciVerification.BanachVertical
