module

public import RicciVerification.LatticePaths
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Polynomial cardinality bounds for the actual source Heisenberg word balls.
Upper bounds inject actual words' endpoints into finite coordinate boxes.
Lower bounds inject boxes into actual reachable points, using the explicit
horizontal and central words from LatticePaths. No growth or reachability
estimate is assumed. The finite-cardinality API is reused from Mathlib
(Apache-2.0). This supplies the ball-counting step of source Proposition 4.1.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace RicciVerification.Lattice

noncomputable section

def wordBallCard (m R : ℕ) : ℕ := Nat.card {h : Point m // h ∈ wordBall m R}

theorem wordBallCard_pos (m R : ℕ) : 0 < wordBallCard m R := by
  letI : Fintype {h : Point m // h ∈ wordBall m R} := (wordBall_finite m R).fintype
  letI : Nonempty {h : Point m // h ∈ wordBall m R} := ⟨⟨1, one_mem_wordBall m R⟩⟩
  exact Nat.card_pos

def signedIndex {M : ℕ} (a : ℤ) (ha : |a| ≤ (M : ℤ)) : Fin (2 * M + 1) :=
  ⟨(a + M).toNat, by have h := abs_le.mp ha; omega⟩

theorem signedIndex_eq {M : ℕ} {a b : ℤ} (ha : |a| ≤ (M : ℤ))
    (hb : |b| ≤ (M : ℤ)) (he : signedIndex a ha = signedIndex b hb) : a = b := by
  have h := congrArg Fin.val he
  dsimp [signedIndex] at h
  have hA := abs_le.mp ha
  have hB := abs_le.mp hb
  omega

abbrev UpperBox (m R : ℕ) :=
  (Fin m → Fin (2 * R + 1)) × ((Fin m → Fin (2 * R + 1)) × Fin (2 * R ^ 2 + 1))

def upperEncode {m R : ℕ} (h : {h : Point m // h ∈ wordBall m R}) : UpperBox m R :=
  let hb := wordBall_coordinate_bounds h.property
  ((fun i => signedIndex (h.val.x i) (hb.1 i)),
    (fun i => signedIndex (h.val.y i) (hb.2.1 i)),
    signedIndex h.val.z (by simpa using hb.2.2))

theorem upperEncode_injective (m R : ℕ) : Function.Injective (@upperEncode m R) := by
  intro h k he
  apply Subtype.ext
  apply Point.ext
  · funext i
    exact signedIndex_eq ((wordBall_coordinate_bounds h.property).1 i)
      ((wordBall_coordinate_bounds k.property).1 i)
      (congrArg (fun b : UpperBox m R => b.1 i) he)
  · funext i
    exact signedIndex_eq ((wordBall_coordinate_bounds h.property).2.1 i)
      ((wordBall_coordinate_bounds k.property).2.1 i)
      (congrArg (fun b : UpperBox m R => b.2.1 i) he)
  · exact signedIndex_eq (by simpa using (wordBall_coordinate_bounds h.property).2.2)
      (by simpa using (wordBall_coordinate_bounds k.property).2.2)
      (congrArg (fun b : UpperBox m R => b.2.2) he)

theorem upperBox_card (m R : ℕ) :
    Nat.card (UpperBox m R) = (2 * R + 1) ^ (2 * m) * (2 * R ^ 2 + 1) := by
  rw [Nat.card_eq_fintype_card]
  simp only [UpperBox, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [show 2 * m = m + m by omega, pow_add]
  ring

theorem wordBallCard_upper_box (m R : ℕ) :
    wordBallCard m R ≤ (2 * R + 1) ^ (2 * m) * (2 * R ^ 2 + 1) := by
  have h := Nat.card_le_card_of_injective (@upperEncode m R) (upperEncode_injective m R)
  simpa only [wordBallCard, upperBox_card] using h

theorem wordBallCard_upper_power (m R : ℕ) (hR : 1 ≤ R) :
    wordBallCard m R ≤ 3 ^ (2 * m + 1) * R ^ (2 * m + 2) := by
  have hx : 2 * R + 1 ≤ 3 * R := by omega
  have hz : 2 * R ^ 2 + 1 ≤ 3 * R ^ 2 := by nlinarith
  calc
    wordBallCard m R ≤ (2 * R + 1) ^ (2 * m) * (2 * R ^ 2 + 1) :=
      wordBallCard_upper_box m R
    _ ≤ (3 * R) ^ (2 * m) * (3 * R ^ 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hx _) hz
    _ = 3 ^ (2 * m + 1) * R ^ (2 * m + 2) := by
      simp only [mul_pow, pow_add, pow_one]
      ring

abbrev PositiveBox (m k : ℕ) :=
  (Fin m → Fin (k + 1)) × ((Fin m → Fin (k + 1)) × Fin (k ^ 2 + 1))

def positiveBoxPoint {m k : ℕ} (b : PositiveBox m k) : Point m :=
  ⟨(fun i => ((b.1 i : ℕ) : ℤ)), (fun i => ((b.2.1 i : ℕ) : ℤ)), ((b.2.2 : ℕ) : ℤ)⟩

theorem positiveBoxPoint_injective (m k : ℕ) : Function.Injective (@positiveBoxPoint m k) := by
  intro b c he
  apply Prod.ext
  · funext i
    apply Fin.ext
    have h := congrArg (fun a : Point m => a.x i) he
    dsimp [positiveBoxPoint] at h
    exact_mod_cast h
  · apply Prod.ext
    · funext i
      apply Fin.ext
      have h := congrArg (fun a : Point m => a.y i) he
      dsimp [positiveBoxPoint] at h
      exact_mod_cast h
    · apply Fin.ext
      have h := congrArg (fun a : Point m => a.z) he
      dsimp [positiveBoxPoint] at h
      exact_mod_cast h

theorem positiveBoxPoint_bounds {m k : ℕ} (b : PositiveBox m k) :
    (∀ i, ((positiveBoxPoint b).x i).natAbs ≤ k) ∧
    (∀ i, ((positiveBoxPoint b).y i).natAbs ≤ k) ∧
    (positiveBoxPoint b).z.natAbs ≤ k ^ 2 := by
  simp only [positiveBoxPoint, Int.natAbs_natCast]
  exact ⟨fun i => Nat.le_of_lt_succ (b.1 i).isLt,
    fun i => Nat.le_of_lt_succ (b.2.1 i).isLt, Nat.le_of_lt_succ b.2.2.isLt⟩

theorem positiveBoxPoint_zero {m : ℕ} (b : PositiveBox m 0) : positiveBoxPoint b = 1 := by
  have h := positiveBoxPoint_bounds b
  apply Point.ext
  · funext i
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (h.1 i))
  · funext i
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (h.2.1 i))
  · exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h.2.2)

theorem positiveBoxPoint_eq_one {m k : ℕ} (hk : k = 0) (b : PositiveBox m k) :
    positiveBoxPoint b = 1 := by
  subst k
  exact positiveBoxPoint_zero b

theorem positiveBox_card (m k : ℕ) :
    Nat.card (PositiveBox m k) = (k + 1) ^ (2 * m) * (k ^ 2 + 1) := by
  rw [Nat.card_eq_fintype_card]
  simp only [PositiveBox, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [show 2 * m = m + m by omega, pow_add]
  ring

/-- A quantitative lower count from an injective box of actual reachable
integer points. The constant is explicit and independent of the radius. -/
theorem wordBallCard_lower_power {m : ℕ} (hm0 : 0 < m) (hm2 : m ≤ 2) (R : ℕ) :
    R ^ (2 * m + 2) ≤ 2 * 32 ^ (2 * m + 2) * wordBallCard m R := by
  classical
  let k := R / 32
  letI : Fintype {h : Point m // h ∈ wordBall m R} := (wordBall_finite m R).fintype
  have hmem (b : PositiveBox m k) : positiveBoxPoint b ∈ wordBall m R := by
    by_cases hk : k = 0
    · rw [positiveBoxPoint_eq_one hk b]
      exact one_mem_wordBall m R
    · have hbudget : 2 * m * k + 8 * k + 2 ≤ R := by
        have hkR : 32 * k ≤ R := by dsimp [k]; omega
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        nlinarith [Nat.mul_le_mul_right k hm2]
      have hb := positiveBoxPoint_bounds b
      exact wordBall_mono hbudget (coordinate_box_mem_wordBall ⟨0, hm0⟩ k
        (positiveBoxPoint b) hb.1 hb.2.1 hb.2.2)
  let embed : PositiveBox m k → {h : Point m // h ∈ wordBall m R} :=
    fun b => ⟨positiveBoxPoint b, hmem b⟩
  have he : Function.Injective embed := by
    intro b c h
    exact positiveBoxPoint_injective m k (congrArg Subtype.val h)
  have hbox : (k + 1) ^ (2 * m) * (k ^ 2 + 1) ≤ wordBallCard m R := by
    simpa only [positiveBox_card, wordBallCard] using Nat.card_le_card_of_injective embed he
  have hR : R ≤ 32 * (k + 1) := by dsimp [k]; omega
  have hs : (k + 1) ^ 2 ≤ 2 * (k ^ 2 + 1) := by nlinarith
  calc
    R ^ (2 * m + 2) ≤ (32 * (k + 1)) ^ (2 * m + 2) := Nat.pow_le_pow_left hR _
    _ = 32 ^ (2 * m + 2) * ((k + 1) ^ (2 * m) * (k + 1) ^ 2) := by
      rw [mul_pow, pow_add (k + 1) (2 * m) 2]
    _ ≤ 32 ^ (2 * m + 2) * ((k + 1) ^ (2 * m) * (2 * (k ^ 2 + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = 2 * 32 ^ (2 * m + 2) * ((k + 1) ^ (2 * m) * (k ^ 2 + 1)) := by ring
    _ ≤ 2 * 32 ^ (2 * m + 2) * wordBallCard m R := Nat.mul_le_mul_left _ hbox

/-- Both growth constants can be chosen independently of `m=1,2`. -/
theorem wordBallCard_growth {m R : ℕ} (hm : m = 1 ∨ m = 2) (hR : 1 ≤ R) :
    R ^ (2 * m + 2) ≤ (2 * 32 ^ 6) * wordBallCard m R ∧
      wordBallCard m R ≤ 3 ^ 5 * R ^ (2 * m + 2) := by
  have hm0 : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm2 : m ≤ 2 := by rcases hm with rfl | rfl <;> omega
  have hL : 2 * 32 ^ (2 * m + 2) ≤ 2 * 32 ^ 6 := by
    rcases hm with rfl | rfl <;> norm_num
  have hU : 3 ^ (2 * m + 1) ≤ 3 ^ 5 := by
    rcases hm with rfl | rfl <;> norm_num
  exact ⟨(wordBallCard_lower_power hm0 hm2 R).trans (Nat.mul_le_mul_right _ hL),
    (wordBallCard_upper_power m R hR).trans (Nat.mul_le_mul_right _ hU)⟩

def ballRatioConstant : ℕ := 2 * 32 ^ 6 * 3 ^ 5 * 21 ^ 6

/-- Uniform source ball-growth comparison for both Heisenberg groups.
The explicit multiplier is absolute, including all small radii. -/
theorem wordBallCard_twentyOne {m R : ℕ} (hm : m = 1 ∨ m = 2) (hR : 1 ≤ R) :
    wordBallCard m (21 * R) ≤ ballRatioConstant * wordBallCard m R := by
  have hm0 : 0 < m := by rcases hm with rfl | rfl <;> omega
  have hm2 : m ≤ 2 := by rcases hm with rfl | rfl <;> omega
  have hu := wordBallCard_upper_power m (21 * R) (by omega)
  have hl := wordBallCard_lower_power hm0 hm2 R
  have hcoef : (3 ^ (2 * m + 1) * 21 ^ (2 * m + 2)) * (2 * 32 ^ (2 * m + 2)) ≤
      ballRatioConstant := by
    rcases hm with rfl | rfl <;> norm_num [ballRatioConstant]
  calc
    wordBallCard m (21 * R) ≤
        (3 ^ (2 * m + 1) * 21 ^ (2 * m + 2)) * R ^ (2 * m + 2) := by
      simpa only [mul_pow, mul_assoc] using hu
    _ ≤ (3 ^ (2 * m + 1) * 21 ^ (2 * m + 2)) *
        (2 * 32 ^ (2 * m + 2) * wordBallCard m R) := Nat.mul_le_mul_left _ hl
    _ ≤ ballRatioConstant * wordBallCard m R := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hcoef

theorem wordBallCard_ratio {m R : ℕ} (hm : m = 1 ∨ m = 2) (hR : 1 ≤ R) :
    (wordBallCard m (21 * R) : ℝ) / (wordBallCard m R : ℝ) ≤ ballRatioConstant := by
  have hpos : (0 : ℝ) < wordBallCard m R := by exact_mod_cast wordBallCard_pos m R
  apply (div_le_iff₀ hpos).mpr
  exact_mod_cast wordBallCard_twentyOne hm hR

#print axioms wordBallCard_upper_box
#print axioms wordBallCard_upper_power
#print axioms wordBallCard_lower_power
#print axioms wordBallCard_growth
#print axioms wordBallCard_twentyOne
#print axioms wordBallCard_ratio

end
end RicciVerification.Lattice
