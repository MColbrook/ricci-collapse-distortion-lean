module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Algebra for the unnormalised frame `(R, X_i, Y_i, Z)` of the metric
`dr² + a² ∑ (dx_i² + dy_i²) + b² (dz - ∑ x_i dy_i)²`.

This module computes the Koszul expression from its six defining terms.
It does not assume connection coefficients or assert a curvature result.
The companion geometric probe derives an actual Levi-Civita connection
formula from actual metric, derivative and bracket hypotheses.
-/

@[expose] public section

open scoped BigOperators

namespace RicciVerification.WarpedHeisenberg

noncomputable section

abbrev Coeff (m : ℕ) := ℝ × (Fin m → ℝ) × (Fin m → ℝ) × ℝ

def horizontal {m : ℕ} (u v : Coeff m) : ℝ :=
  ∑ i, (u.2.1 i * v.2.1 i + u.2.2.1 i * v.2.2.1 i)

def omega {m : ℕ} (u v : Coeff m) : ℝ :=
  ∑ i, (u.2.1 i * v.2.2.1 i - u.2.2.1 i * v.2.1 i)

def bracket {m : ℕ} (u v : Coeff m) : Coeff m := (0, 0, 0, omega u v)

def metric {m : ℕ} (A B : ℝ) (u v : Coeff m) : ℝ :=
  u.1 * v.1 + A ^ 2 * horizontal u v + B ^ 2 * u.2.2.2 * v.2.2.2

def metricDerivative {m : ℕ} (A Ap B Bp : ℝ) (w u v : Coeff m) : ℝ :=
  2 * A * Ap * w.1 * horizontal u v +
    2 * B * Bp * w.1 * u.2.2.2 * v.2.2.2

def koszul {m : ℕ} (A Ap B Bp : ℝ) (u v w : Coeff m) : ℝ :=
  metricDerivative A Ap B Bp u v w + metricDerivative A Ap B Bp v w u -
    metricDerivative A Ap B Bp w u v + metric A B (bracket u v) w -
    metric A B (bracket u w) v - metric A B (bracket v w) u

/-- Candidate coefficients, derived below from the metric Koszul expression. -/
def gamma {m : ℕ} (A Ap B Bp : ℝ) (u v : Coeff m) : Coeff m :=
  (-A * Ap * horizontal u v - B * Bp * u.2.2.2 * v.2.2.2,
    fun i ↦ Ap / A * (u.1 * v.2.1 i + v.1 * u.2.1 i) +
      B ^ 2 / (2 * A ^ 2) * (u.2.2.1 i * v.2.2.2 + u.2.2.2 * v.2.2.1 i),
    fun i ↦ Ap / A * (u.1 * v.2.2.1 i + v.1 * u.2.2.1 i) -
      B ^ 2 / (2 * A ^ 2) * (u.2.1 i * v.2.2.2 + u.2.2.2 * v.2.1 i),
    Bp / B * (u.1 * v.2.2.2 + v.1 * u.2.2.2) + omega u v / 2)

theorem horizontal_comm {m : ℕ} (u v : Coeff m) : horizontal u v = horizontal v u := by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem omega_swap {m : ℕ} (u v : Coeff m) : omega u v = -omega v u := by
  rw [omega, omega, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem horizontal_bracket_left {m : ℕ} (u v w : Coeff m) :
    horizontal (bracket u v) w = 0 := by
  simp [horizontal, bracket]

theorem metric_bracket_swap {m : ℕ} (A B : ℝ) (u v w : Coeff m) :
    metric A B (bracket v u) w = -metric A B (bracket u v) w := by
  unfold metric
  rw [horizontal_bracket_left, horizontal_bracket_left]
  simp only [bracket, zero_mul, mul_zero, zero_add, add_zero]
  rw [omega_swap v u]
  ring

theorem horizontal_gamma {m : ℕ} (A Ap B Bp : ℝ) (u v w : Coeff m) :
    horizontal (gamma A Ap B Bp u v) w =
      Ap / A * (u.1 * horizontal v w + v.1 * horizontal u w) +
      B ^ 2 / (2 * A ^ 2) * (v.2.2.2 * omega w u + u.2.2.2 * omega w v) := by
  unfold horizontal omega
  simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [gamma]
  ring

theorem two_metric_gamma_eq_koszul {m : ℕ} {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (Ap Bp : ℝ) (u v w : Coeff m) :
    2 * metric A B (gamma A Ap B Bp u v) w = koszul A Ap B Bp u v w := by
  unfold koszul metricDerivative metric
  rw [horizontal_gamma]
  simp only [horizontal_bracket_left]
  simp only [bracket, zero_mul, mul_zero, zero_add, add_zero]
  dsimp [gamma]
  rw [horizontal_comm w u, omega_swap w u, omega_swap w v]
  field_simp [hA, hB]
  ring

end
end RicciVerification.WarpedHeisenberg
