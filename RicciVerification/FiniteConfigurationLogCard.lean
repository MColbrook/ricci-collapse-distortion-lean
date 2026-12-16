module

public import RicciVerification.FiniteConfigurationCardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact logarithm comparison for cardinality and scale of the actual finite
configurations. These supply the cardinality reformulation in Theorem 1.3.
The counting and generator-word proofs are reused from the checked modules. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.HilbertVertical
noncomputable section

open RicciVerification.Lattice

theorem wordBallCard_ge_radius_add_one {m : ℕ} (hm : 0 < m) (n : ℕ) :
    n + 1 ≤ wordBallCard m n := by
  classical
  letI : Fintype {h : Point m // h ∈ wordBall m n} := (wordBall_finite m n).fintype
  let j : Fin m := ⟨0, hm⟩
  let embed : Fin (n + 1) → {h : Point m // h ∈ wordBall m n} := fun k =>
    ⟨xAxis j (k : ℤ), wordBall_mono (Nat.le_of_lt_succ k.isLt)
      (by simpa using xAxis_mem_wordBall j (k : ℤ))⟩
  have he : Function.Injective embed := by
    intro k l he
    apply Fin.ext
    have h := congrArg (fun q : {h : Point m // h ∈ wordBall m n} => q.val.x j) he
    change (xAxis j (k : ℤ)).x j = (xAxis j (l : ℤ)).x j at h
    simp only [xAxis, Pi.single_eq_same] at h
    exact_mod_cast h
  have h := Nat.card_le_card_of_injective embed he
  simpa only [Nat.card_fin, wordBallCard] using h

theorem orbitConfiguration_card_ge_radius_add_one {p m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    n + 1 ≤ Nat.card (orbitConfiguration p m n) := by
  rw [orbitConfiguration_card hn]
  exact wordBallCard_ge_radius_add_one hm n

theorem orbitConfiguration_log_card_comparison {p m n : ℕ} (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ Real.log (Nat.card (orbitConfiguration p m n) : ℝ) ∧
      Real.log (Nat.card (orbitConfiguration p m n) : ℝ) ≤ 500 * Real.log (n : ℝ) := by
  have hmpos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm2 : m ≤ 2 := by rcases hm with rfl | rfl <;> omega
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcard := orbitConfiguration_card_ge_radius_add_one (p := p) (n := n) hmpos (by omega)
  have hcardpos : (0 : ℝ) < Nat.card (orbitConfiguration p m n) := by exact_mod_cast (show 0 < Nat.card (orbitConfiguration p m n) by omega)
  constructor
  · apply Real.log_le_log hnpos
    exact_mod_cast (show n ≤ Nat.card (orbitConfiguration p m n) by omega)
  · have hg := (orbitConfiguration_card_growth (p := p) hm hn1).2
    have hpow : n^(2*m+2) ≤ n^6 := Nat.pow_le_pow_right hn1 (by omega)
    have hb : Nat.card (orbitConfiguration p m n) ≤ 243 * n^6 := by
      calc
        _ ≤ 3^5 * n^(2*m+2) := hg
        _ ≤ 3^5 * n^6 := Nat.mul_le_mul_left _ hpow
        _ = _ := by norm_num
    have hbR : (Nat.card (orbitConfiguration p m n) : ℝ) ≤ 243 * (n : ℝ)^6 := by exact_mod_cast hb
    have hlog := Real.log_le_log hcardpos hbR
    rw [Real.log_mul (by norm_num : (243 : ℝ) ≠ 0) (pow_ne_zero 6 hnpos.ne'), Real.log_pow] at hlog
    have hconstant : Real.log (243 : ℝ) ≤ 242 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 243)
      norm_num at h
      exact h
    have hlogn := log_nat_ge_half hn
    change Real.log (Nat.card (orbitConfiguration p m n) : ℝ) ≤
      Real.log (243 : ℝ) + 6 * Real.log (n : ℝ) at hlog
    nlinarith

end
end RicciVerification.HilbertVertical
