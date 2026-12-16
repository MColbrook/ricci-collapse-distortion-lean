module

public import RicciVerification.GeneralOrbit
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring

/-!
# The source's integer Heisenberg word balls

These are actual words in the four signed horizontal generators for each
coordinate. Integer coordinates use exactly `z+z'+sum x_i*y'_i`; their
realification agrees with the already constructed real Heisenberg law.
The Group and list-product infrastructure is reused from Mathlib
(Apache-2.0), with all concrete group laws proved below.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace RicciVerification.Lattice

@[ext] structure Point (m : ℕ) where
  x : Fin m → ℤ
  y : Fin m → ℤ
  z : ℤ
  deriving DecidableEq

def multiply {m : ℕ} (h k : Point m) : Point m :=
  ⟨h.x + k.x, h.y + k.y, h.z + k.z + ∑ j, h.x j * k.y j⟩

def identity (m : ℕ) : Point m := ⟨0, 0, 0⟩

def inverse {m : ℕ} (h : Point m) : Point m :=
  ⟨-h.x, -h.y, -h.z + ∑ j, h.x j * h.y j⟩

instance {m : ℕ} : Group (Point m) where
  mul := multiply
  one := identity m
  inv := inverse
  mul_assoc h k l := by
    change multiply (multiply h k) l = multiply h (multiply k l)
    apply Point.ext
    · funext j; simp [multiply, add_assoc]
    · funext j; simp [multiply, add_assoc]
    · simp [multiply, add_mul, mul_add, Finset.sum_add_distrib]; ring
  one_mul h := by
    change multiply (identity m) h = h
    ext <;> simp [multiply, identity]
  mul_one h := by
    change multiply h (identity m) = h
    ext <;> simp [multiply, identity]
  inv_mul_cancel h := by
    change multiply (inverse h) h = identity m
    apply Point.ext
    · funext j; simp [multiply, inverse, identity]
    · funext j; simp [multiply, inverse, identity]
    · simp [multiply, inverse, identity, neg_mul, Finset.sum_neg_distrib]

@[simp] theorem mul_x {m : ℕ} (h k : Point m) (j : Fin m) :
    (h * k).x j = h.x j + k.x j := rfl
@[simp] theorem mul_y {m : ℕ} (h k : Point m) (j : Fin m) :
    (h * k).y j = h.y j + k.y j := rfl
@[simp] theorem mul_z {m : ℕ} (h k : Point m) :
    (h * k).z = h.z + k.z + ∑ j, h.x j * k.y j := rfl
@[simp] theorem one_x {m : ℕ} (j : Fin m) : (1 : Point m).x j = 0 := rfl
@[simp] theorem one_y {m : ℕ} (j : Fin m) : (1 : Point m).y j = 0 := rfl
@[simp] theorem one_z (m : ℕ) : (1 : Point m).z = 0 := rfl
@[simp] theorem inv_x {m : ℕ} (h : Point m) (j : Fin m) : (h⁻¹).x j = -h.x j := rfl
@[simp] theorem inv_y {m : ℕ} (h : Point m) (j : Fin m) : (h⁻¹).y j = -h.y j := rfl
@[simp] theorem inv_z {m : ℕ} (h : Point m) :
    (h⁻¹).z = -h.z + ∑ j, h.x j * h.y j := rfl

def realify {m : ℕ} (h : Point m) : HeisenbergPoint m :=
  ⟨fun j => h.x j, fun j => h.y j, h.z⟩

theorem realify_injective (m : ℕ) : Function.Injective (realify (m := m)) := by
  intro h k he
  apply Point.ext
  · funext j
    have hj := congrArg (fun q : HeisenbergPoint m => q.x j) he
    dsimp [realify] at hj
    exact_mod_cast hj
  · funext j
    have hj := congrArg (fun q : HeisenbergPoint m => q.y j) he
    dsimp [realify] at hj
    exact_mod_cast hj
  · have hj := congrArg HeisenbergPoint.z he
    dsimp [realify] at hj
    exact_mod_cast hj

@[simp] theorem realify_mul {m : ℕ} (h k : Point m) :
    realify (h * k) = heisenbergMul (realify h) (realify k) := by
  apply HeisenbergPoint.ext
  · funext j; simp [realify, heisenbergMul]
  · funext j; simp [realify, heisenbergMul]
  · simp [realify, heisenbergMul, Int.cast_sum]

@[simp] theorem realify_one (m : ℕ) : realify (1 : Point m) = heisenbergIdentity m := by
  ext <;> simp [realify, heisenbergIdentity]

@[simp] theorem realify_inv {m : ℕ} (h : Point m) :
    realify h⁻¹ = heisenbergInv (realify h) := by
  apply HeisenbergPoint.ext
  · funext j; simp [realify, heisenbergInv, inverse]
  · funext j; simp [realify, heisenbergInv, inverse]
  · simp [realify, heisenbergInv, inverse, Int.cast_sum]

inductive Letter (m : ℕ) where
  | xPos (j : Fin m)
  | xNeg (j : Fin m)
  | yPos (j : Fin m)
  | yNeg (j : Fin m)
  deriving DecidableEq, Fintype

def Letter.value {m : ℕ} : Letter m → Point m
  | .xPos j => ⟨Pi.single j 1, 0, 0⟩
  | .xNeg j => ⟨Pi.single j (-1), 0, 0⟩
  | .yPos j => ⟨0, Pi.single j 1, 0⟩
  | .yNeg j => ⟨0, Pi.single j (-1), 0⟩

def Letter.reverse {m : ℕ} : Letter m → Letter m
  | .xPos j => .xNeg j
  | .xNeg j => .xPos j
  | .yPos j => .yNeg j
  | .yNeg j => .yPos j

@[simp] theorem realify_xPos {m : ℕ} (j : Fin m) :
    realify (Letter.xPos j).value = heisenbergX j 1 := by
  ext i <;> simp [realify, Letter.value, heisenbergX, Pi.single_apply, eq_comm]

@[simp] theorem realify_xNeg {m : ℕ} (j : Fin m) :
    realify (Letter.xNeg j).value = heisenbergX j (-1) := by
  ext i <;> simp [realify, Letter.value, heisenbergX, Pi.single_apply, eq_comm]

@[simp] theorem realify_yPos {m : ℕ} (j : Fin m) :
    realify (Letter.yPos j).value = heisenbergY j 1 := by
  ext i <;> simp [realify, Letter.value, heisenbergY, Pi.single_apply, eq_comm]

@[simp] theorem realify_yNeg {m : ℕ} (j : Fin m) :
    realify (Letter.yNeg j).value = heisenbergY j (-1) := by
  ext i <;> simp [realify, Letter.value, heisenbergY, Pi.single_apply, eq_comm]

@[simp] theorem Letter.value_reverse {m : ℕ} (s : Letter m) :
    s.reverse.value = s.value⁻¹ := by
  cases s <;> ext i <;> simp [Letter.reverse, Letter.value, Pi.single_apply]
    <;> split_ifs <;> norm_num

def evaluate {m : ℕ} (w : List (Letter m)) : Point m := (w.map Letter.value).prod

@[simp] theorem evaluate_nil (m : ℕ) : evaluate ([] : List (Letter m)) = 1 := rfl
@[simp] theorem evaluate_cons {m : ℕ} (s : Letter m) (w : List (Letter m)) :
    evaluate (s :: w) = s.value * evaluate w := rfl
@[simp] theorem evaluate_append {m : ℕ} (v w : List (Letter m)) :
    evaluate (v ++ w) = evaluate v * evaluate w := by simp [evaluate]

@[simp] theorem evaluate_inverse {m : ℕ} (w : List (Letter m)) :
    evaluate ((w.map Letter.reverse).reverse) = (evaluate w)⁻¹ := by
  simp [evaluate, List.map_reverse, List.map_map, Function.comp_def, List.prod_inv_reverse]

/-- Exactly the source's ball of radius `n` for the signed horizontal generators. -/
def wordBall (m n : ℕ) : Set (Point m) :=
  {h | ∃ w : List (Letter m), w.length ≤ n ∧ evaluate w = h}

theorem wordBall_finite (m n : ℕ) : (wordBall m n).Finite := by
  have hs := (List.finite_length_le (Letter m) n).image (evaluate (m := m))
  convert hs using 1
  ext h
  rfl

theorem wordBall_difference {m n : ℕ} {h k : Point m}
    (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    h⁻¹ * k ∈ wordBall m (2 * n) := by
  obtain ⟨v, hv, rfl⟩ := hh
  obtain ⟨w, hw, rfl⟩ := hk
  refine ⟨(v.map Letter.reverse).reverse ++ w, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse, List.length_map]
    omega
  · simp

/-- Coordinate bounds are proved by induction over actual generator words. -/
theorem evaluate_coordinate_bounds {m : ℕ} (w : List (Letter m)) :
    (∀ j, |(evaluate w).x j| ≤ (w.length : ℤ)) ∧
    (∀ j, |(evaluate w).y j| ≤ (w.length : ℤ)) ∧
    |(evaluate w).z| ≤ (w.length : ℤ) ^ 2 := by
  induction w with
  | nil => simp
  | cons s w ih =>
    have hn : (0 : ℤ) ≤ w.length := by positivity
    have hx (j : Fin m) := ih.1 j
    have hy (j : Fin m) := ih.2.1 j
    have hz := ih.2.2
    have ha (a b : ℤ) : |a + b| ≤ |a| + |b| := abs_add_le a b
    cases s with
    | xPos i =>
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hij : j = i
        · subst j
          simpa [Letter.value] using (ha 1 ((evaluate w).x i)).trans (by norm_num; linarith [hx i])
        · simpa [Letter.value, Pi.single_apply, hij] using (hx j).trans (by omega)
      · intro j; simpa [Letter.value] using (hy j).trans (by omega)
      · simp only [evaluate_cons, mul_z, Letter.value, Pi.single_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add]
        have hab := ha (evaluate w).z ((evaluate w).y i)
        norm_num only [List.length_cons, Nat.cast_add, Nat.cast_one]
        nlinarith [hab, hy i]
    | xNeg i =>
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hij : j = i
        · subst j
          simpa [Letter.value] using (ha (-1) ((evaluate w).x i)).trans (by norm_num; linarith [hx i])
        · simpa [Letter.value, Pi.single_apply, hij] using (hx j).trans (by omega)
      · intro j; simpa [Letter.value] using (hy j).trans (by omega)
      · simp only [evaluate_cons, mul_z, Letter.value, Pi.single_apply, ite_mul,
          neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add]
        have hab := ha (evaluate w).z (-(evaluate w).y i)
        norm_num only [List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [abs_neg] at hab
        nlinarith [hab, hy i]
    | yPos i =>
      refine ⟨?_, ?_, ?_⟩
      · intro j; simpa [Letter.value] using (hx j).trans (by omega)
      · intro j
        by_cases hij : j = i
        · subst j
          simpa [Letter.value] using (ha 1 ((evaluate w).y i)).trans (by norm_num; linarith [hy i])
        · simpa [Letter.value, Pi.single_apply, hij] using (hy j).trans (by omega)
      · simpa [Letter.value] using hz.trans (by nlinarith)
    | yNeg i =>
      refine ⟨?_, ?_, ?_⟩
      · intro j; simpa [Letter.value] using (hx j).trans (by omega)
      · intro j
        by_cases hij : j = i
        · subst j
          simpa [Letter.value] using (ha (-1) ((evaluate w).y i)).trans (by norm_num; linarith [hy i])
        · simpa [Letter.value, Pi.single_apply, hij] using (hy j).trans (by omega)
      · simpa [Letter.value] using hz.trans (by nlinarith)

theorem wordBall_coordinate_bounds {m n : ℕ} {h : Point m} (hh : h ∈ wordBall m n) :
    (∀ j, |h.x j| ≤ (n : ℤ)) ∧ (∀ j, |h.y j| ≤ (n : ℤ)) ∧ |h.z| ≤ (n : ℤ)^2 := by
  obtain ⟨w, hw, rfl⟩ := hh
  have hwZ : (w.length : ℤ) ≤ n := by exact_mod_cast hw
  have hb := evaluate_coordinate_bounds w
  refine ⟨fun j => (hb.1 j).trans hwZ, fun j => (hb.2.1 j).trans hwZ, ?_⟩
  exact hb.2.2.trans (by nlinarith [show (0 : ℤ) ≤ w.length by positivity])

#print axioms wordBall_difference
#print axioms wordBall_finite
#print axioms evaluate_coordinate_bounds
#print axioms wordBall_coordinate_bounds

end RicciVerification.Lattice
