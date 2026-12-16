module

public import RicciVerification.LatticeBalls
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Actual signed-horizontal words in the source integer Heisenberg group.
The central construction is the square plus remainder rectangle in the
proof of source Proposition 4.1 (TeX lines 367--374). Its exact group
commutator is reused from `heisenberg_rectangle_commutator`, already
proved for the source's nonsymmetric coordinates. Natural square-root
estimates are reused from Mathlib (Floris van Doorn, Leonardo de Moura,
Jeremy Avigad and Mario Carneiro, Apache-2.0).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace RicciVerification.Lattice

def xAxis {m : ℕ} (j : Fin m) (t : ℤ) : Point m := ⟨Pi.single j t, 0, 0⟩
def yAxis {m : ℕ} (j : Fin m) (t : ℤ) : Point m := ⟨0, Pi.single j t, 0⟩
def central (m : ℕ) (t : ℤ) : Point m := ⟨0, 0, t⟩

def xVector {m : ℕ} (x : Fin m → ℤ) : Point m := ⟨x, 0, 0⟩
def yVector {m : ℕ} (y : Fin m → ℤ) : Point m := ⟨0, y, 0⟩

@[simp] theorem xAxis_zero {m : ℕ} (j : Fin m) : xAxis j 0 = 1 := by
  ext i <;> simp [xAxis, Pi.single_apply]

@[simp] theorem yAxis_zero {m : ℕ} (j : Fin m) : yAxis j 0 = 1 := by
  ext i <;> simp [yAxis, Pi.single_apply]

@[simp] theorem central_zero (m : ℕ) : central m 0 = 1 := rfl

theorem xAxis_add {m : ℕ} (j : Fin m) (s t : ℤ) :
    xAxis j s * xAxis j t = xAxis j (s + t) := by
  ext i <;> simp [xAxis, Pi.single_apply] <;> split_ifs <;> simp

theorem yAxis_add {m : ℕ} (j : Fin m) (s t : ℤ) :
    yAxis j s * yAxis j t = yAxis j (s + t) := by
  ext i <;> simp [yAxis, Pi.single_apply] <;> split_ifs <;> simp

@[simp] theorem central_add (m : ℕ) (s t : ℤ) :
    central m s * central m t = central m (s + t) := by
  ext i <;> simp [central]

@[simp] theorem central_inv (m : ℕ) (t : ℤ) : (central m t)⁻¹ = central m (-t) := by
  ext i <;> simp [central]

@[simp] theorem realify_xAxis {m : ℕ} (j : Fin m) (t : ℤ) :
    realify (xAxis j t) = heisenbergX j (t : ℝ) := by
  ext i <;> simp [realify, xAxis, heisenbergX, Pi.single_apply, eq_comm]

@[simp] theorem realify_yAxis {m : ℕ} (j : Fin m) (t : ℤ) :
    realify (yAxis j t) = heisenbergY j (t : ℝ) := by
  ext i <;> simp [realify, yAxis, heisenbergY, Pi.single_apply, eq_comm]

@[simp] theorem realify_central (m : ℕ) (t : ℤ) :
    realify (central m t) = heisenbergZ m (t : ℝ) := by
  ext i <;> simp [realify, central, heisenbergZ]

theorem rectangle_central {m : ℕ} (j : Fin m) (s t : ℤ) :
    xAxis j s * yAxis j t * (xAxis j s)⁻¹ * (yAxis j t)⁻¹ = central m (s * t) := by
  apply realify_injective m
  simpa only [realify_mul, realify_inv, realify_xAxis, realify_yAxis,
    realify_central, Int.cast_mul, heisenbergCommutator] using
    heisenberg_rectangle_commutator j (s : ℝ) (t : ℝ)

theorem wordBall_mono {m R S : ℕ} (hRS : R ≤ S) : wordBall m R ⊆ wordBall m S := by
  rintro h ⟨w, hw, he⟩
  exact ⟨w, hw.trans hRS, he⟩

theorem one_mem_wordBall (m R : ℕ) : (1 : Point m) ∈ wordBall m R :=
  ⟨[], by simp, rfl⟩

theorem mul_mem_wordBall {m R S : ℕ} {h k : Point m}
    (hh : h ∈ wordBall m R) (hk : k ∈ wordBall m S) :
    h * k ∈ wordBall m (R + S) := by
  obtain ⟨v, hv, rfl⟩ := hh
  obtain ⟨w, hw, rfl⟩ := hk
  exact ⟨v ++ w, by simpa using Nat.add_le_add hv hw, evaluate_append v w⟩

theorem inv_mem_wordBall {m R : ℕ} {h : Point m} (hh : h ∈ wordBall m R) :
    h⁻¹ ∈ wordBall m R := by
  obtain ⟨w, hw, rfl⟩ := hh
  exact ⟨(w.map Letter.reverse).reverse, by simpa using hw, evaluate_inverse w⟩

theorem evaluate_replicate_xPos {m : ℕ} (j : Fin m) (n : ℕ) :
    evaluate (List.replicate n (Letter.xPos j)) = xAxis j (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, evaluate_cons, ih]
    change xAxis j 1 * xAxis j (n : ℤ) = _
    rw [xAxis_add]
    congr 1 <;> omega

theorem evaluate_replicate_xNeg {m : ℕ} (j : Fin m) (n : ℕ) :
    evaluate (List.replicate n (Letter.xNeg j)) = xAxis j (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, evaluate_cons, ih]
    change xAxis j (-1) * xAxis j (-(n : ℤ)) = _
    rw [xAxis_add]
    congr 1 <;> omega

theorem evaluate_replicate_yPos {m : ℕ} (j : Fin m) (n : ℕ) :
    evaluate (List.replicate n (Letter.yPos j)) = yAxis j (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, evaluate_cons, ih]
    change yAxis j 1 * yAxis j (n : ℤ) = _
    rw [yAxis_add]
    congr 1 <;> omega

theorem evaluate_replicate_yNeg {m : ℕ} (j : Fin m) (n : ℕ) :
    evaluate (List.replicate n (Letter.yNeg j)) = yAxis j (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, evaluate_cons, ih]
    change yAxis j (-1) * yAxis j (-(n : ℤ)) = _
    rw [yAxis_add]
    congr 1 <;> omega

theorem xAxis_mem_wordBall {m : ℕ} (j : Fin m) (t : ℤ) :
    xAxis j t ∈ wordBall m t.natAbs := by
  cases t with
  | ofNat n => exact ⟨List.replicate n (.xPos j), by simp, evaluate_replicate_xPos j n⟩
  | negSucc n =>
    refine ⟨List.replicate (n + 1) (.xNeg j), by simp, ?_⟩
    change evaluate (List.replicate (n + 1) (.xNeg j)) = xAxis j (-((n + 1 : ℕ) : ℤ))
    exact evaluate_replicate_xNeg j (n + 1)

theorem yAxis_mem_wordBall {m : ℕ} (j : Fin m) (t : ℤ) :
    yAxis j t ∈ wordBall m t.natAbs := by
  cases t with
  | ofNat n => exact ⟨List.replicate n (.yPos j), by simp, evaluate_replicate_yPos j n⟩
  | negSucc n =>
    refine ⟨List.replicate (n + 1) (.yNeg j), by simp, ?_⟩
    change evaluate (List.replicate (n + 1) (.yNeg j)) = yAxis j (-((n + 1 : ℕ) : ℤ))
    exact evaluate_replicate_yNeg j (n + 1)

theorem rectangle_mem_wordBall {m : ℕ} (j : Fin m) (s t : ℤ) :
    central m (s * t) ∈ wordBall m (2 * s.natAbs + 2 * t.natAbs) := by
  rw [← rectangle_central j s t]
  exact wordBall_mono (by omega)
    (mul_mem_wordBall (mul_mem_wordBall
      (mul_mem_wordBall (xAxis_mem_wordBall j s) (yAxis_mem_wordBall j t))
      (inv_mem_wordBall (xAxis_mem_wordBall j s)))
      (inv_mem_wordBall (yAxis_mem_wordBall j t)))

/-- Actual central reachability, including the source's `1≤t≤R²` range.
The constructed word consists of a square and a remainder rectangle. -/
theorem central_nat_mem_wordBall {m : ℕ} (j : Fin m) (t R : ℕ) (ht : t ≤ R ^ 2) :
    central m (t : ℤ) ∈ wordBall m (8 * R + 2) := by
  let u := Nat.sqrt t
  let v := t - u ^ 2
  have hu2 : u ^ 2 ≤ t := Nat.sqrt_le' t
  have hu : u ≤ R := by simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt ht
  have hv : v ≤ 2 * u := by
    have h := Nat.sqrt_le_add t
    dsimp [v, u] at *
    nlinarith [Nat.sub_add_cancel hu2]
  have huv : u * u + v = t := by
    simpa only [v, pow_two] using Nat.add_sub_of_le hu2
  have hsq := rectangle_mem_wordBall j (u : ℤ) (u : ℤ)
  have hrem := rectangle_mem_wordBall j (v : ℤ) 1
  have hmul := mul_mem_wordBall hsq hrem
  have he : central m ((u : ℤ) * u) * central m ((v : ℤ) * 1) = central m (t : ℤ) := by
    rw [central_add]
    congr 1
    simp only [mul_one]
    exact_mod_cast huv
  rw [he] at hmul
  apply wordBall_mono (S := 8 * R + 2) ?_ hmul
  simp only [Int.natAbs_natCast, Int.natAbs_one]
  omega

/-- The same actual word bound for either sign of the central coordinate. -/
theorem central_mem_wordBall {m : ℕ} (j : Fin m) (t : ℤ) (R : ℕ)
    (ht : t.natAbs ≤ R ^ 2) : central m t ∈ wordBall m (8 * R + 2) := by
  cases t with
  | ofNat n => exact central_nat_mem_wordBall j n R ht
  | negSucc n =>
    have h := inv_mem_wordBall (central_nat_mem_wordBall j (n + 1) R ht)
    change central m (-((n + 1 : ℕ) : ℤ)) ∈ wordBall m (8 * R + 2)
    simpa only [central_inv] using h

theorem xVector_add {m : ℕ} (x x' : Fin m → ℤ) :
    xVector (x + x') = xVector x * xVector x' := by
  ext i <;> simp [xVector]

theorem yVector_add {m : ℕ} (y y' : Fin m → ℤ) :
    yVector (y + y') = yVector y * yVector y' := by
  ext i <;> simp [yVector]

theorem xVector_mem_wordBall {m : ℕ} (x : Fin m → ℤ) :
    xVector x ∈ wordBall m (∑ j, (x j).natAbs) := by
  classical
  have hs (s : Finset (Fin m)) :
      xVector (∑ j ∈ s, Pi.single j (x j)) ∈ wordBall m (∑ j ∈ s, (x j).natAbs) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change (1 : Point m) ∈ wordBall m 0
      exact one_mem_wordBall m 0
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, xVector_add]
      exact mul_mem_wordBall (xAxis_mem_wordBall j (x j)) ih
  have hx : (∑ j, Pi.single j (x j)) = x := by funext j; simp [Pi.single_apply]
  simpa only [hx] using hs Finset.univ

theorem yVector_mem_wordBall {m : ℕ} (y : Fin m → ℤ) :
    yVector y ∈ wordBall m (∑ j, (y j).natAbs) := by
  classical
  have hs (s : Finset (Fin m)) :
      yVector (∑ j ∈ s, Pi.single j (y j)) ∈ wordBall m (∑ j ∈ s, (y j).natAbs) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change (1 : Point m) ∈ wordBall m 0
      exact one_mem_wordBall m 0
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, yVector_add]
      exact mul_mem_wordBall (yAxis_mem_wordBall j (y j)) ih
  have hy : (∑ j, Pi.single j (y j)) = y := by funext j; simp [Pi.single_apply]
  simpa only [hy] using hs Finset.univ

theorem y_x_central_factorization {m : ℕ} (h : Point m) :
    yVector h.y * xVector h.x * central m h.z = h := by
  ext i <;> simp [xVector, yVector, central]

/-- Every coordinate box point is reachable by actual horizontal letters.
This is the lower-growth input, not an assumed word-ball comparison. -/
theorem coordinate_box_mem_wordBall {m : ℕ} (j : Fin m) (R : ℕ) (h : Point m)
    (hx : ∀ i, (h.x i).natAbs ≤ R) (hy : ∀ i, (h.y i).natAbs ≤ R)
    (hz : h.z.natAbs ≤ R ^ 2) :
    h ∈ wordBall m (2 * m * R + 8 * R + 2) := by
  have hxs : (∑ i, (h.x i).natAbs) ≤ m * R := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
  have hys : (∑ i, (h.y i).natAbs) ≤ m * R := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy i)
  have h := mul_mem_wordBall (mul_mem_wordBall (yVector_mem_wordBall h.y)
    (xVector_mem_wordBall h.x)) (central_mem_wordBall j h.z R hz)
  rw [y_x_central_factorization] at h
  apply wordBall_mono ?_ h
  nlinarith

#print axioms rectangle_central
#print axioms mul_mem_wordBall
#print axioms inv_mem_wordBall
#print axioms central_nat_mem_wordBall
#print axioms central_mem_wordBall
#print axioms coordinate_box_mem_wordBall

end RicciVerification.Lattice
