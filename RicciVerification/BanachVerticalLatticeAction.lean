module

public import RicciVerification.BanachVerticalRegular
public import RicciVerification.LatticePaths
public import RicciVerification.HilbertVerticalUnitary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Genuine Banach displacement bounds on the actual source integer
Heisenberg group. The signed words and square-plus-remainder central word
are reused from `LatticePaths`; the exact central power identity is reused
from `HilbertVerticalUnitary`. No Hilbert structure is used in this file. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Finset
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section
open RicciVerification.Lattice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual source signed-word displacements telescope under any genuine
linear-isometric group representation. -/
theorem evaluate_displacement_le {m : ℕ}
    (ρ : Point m →* (V ≃ₗᵢ[ℝ] V)) (v : V) {D : ℝ}
    (hD : ∀ s : Letter m, ‖ρ s.value v - v‖ ≤ D) (w : List (Letter m)) :
    ‖ρ (evaluate w) v - v‖ ≤ (w.length : ℝ) * D := by
  induction w with
  | nil => simp
  | cons s w ih =>
    have ht := representation_mul_displacement_le ρ s.value (evaluate w) v
    rw [evaluate_cons]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hD s]

theorem wordBall_displacement_le {m R : ℕ}
    (ρ : Point m →* (V ≃ₗᵢ[ℝ] V)) (v : V) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ s : Letter m, ‖ρ s.value v - v‖ ≤ D)
    {g : Point m} (hg : g ∈ wordBall m R) :
    ‖ρ g v - v‖ ≤ (R : ℝ) * D := by
  obtain ⟨w, hw, he⟩ := hg
  rw [← he]
  exact (evaluate_displacement_le ρ v hD w).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hD0)

/-- The four actual source generators in dimension three have displacement
bounded by the sum of the two positive horizontal displacements. -/
theorem heisenberg_one_letter_bound (ρ : Point 1 →* (V ≃ₗᵢ[ℝ] V)) (v : V) (s : Letter 1) :
    ‖ρ s.value v - v‖ ≤
      ‖ρ (Letter.xPos (0 : Fin 1)).value v - v‖ + ‖ρ (Letter.yPos (0 : Fin 1)).value v - v‖ := by
  cases s with
  | xPos j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact le_add_of_nonneg_right (norm_nonneg _)
  | yPos j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact le_add_of_nonneg_left (norm_nonneg _)
  | xNeg j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have he := Letter.value_reverse (Letter.xPos (0 : Fin 1))
    simp only [Letter.reverse] at he
    rw [he, representation_inv_displacement_eq]
    exact le_add_of_nonneg_right (norm_nonneg _)
  | yNeg j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have he := Letter.value_reverse (Letter.yPos (0 : Fin 1))
    simp only [Letter.reverse] at he
    rw [he, representation_inv_displacement_eq]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- Actual source central translations cost at most an explicit constant
times sqrt(t) horizontal displacements, for every t>=1 and every Banach
linear-isometric representation. The word is actually constructed upstream. -/
theorem heisenberg_central_displacement_sqrt_bound
    (ρ : Point 1 →* (V ≃ₗᵢ[ℝ] V)) (v : V) (t : ℕ) (ht : 1 ≤ t) :
    ‖ρ (central 1 (t : ℤ)) v - v‖ ≤ 18 * Real.sqrt (t : ℝ) *
      (‖ρ (Letter.xPos (0 : Fin 1)).value v - v‖ + ‖ρ (Letter.yPos (0 : Fin 1)).value v - v‖) := by
  have hreach := central_nat_mem_wordBall (0 : Fin 1) t (Nat.sqrt t + 1)
    (show t ≤ (Nat.sqrt t + 1)^2 by simpa only [Nat.succ_eq_add_one] using (Nat.lt_succ_sqrt' t).le)
  have hw := wordBall_displacement_le ρ v
    (show 0 ≤ ‖ρ (Letter.xPos (0 : Fin 1)).value v - v‖ +
      ‖ρ (Letter.yPos (0 : Fin 1)).value v - v‖ by positivity)
    (heisenberg_one_letter_bound ρ v) hreach
  have htR : (0 : ℝ) ≤ t := by positivity
  have hs : ((Nat.sqrt t : ℕ) : ℝ)^2 ≤ (t : ℝ) := by exact_mod_cast Nat.sqrt_le' t
  have hroot : (Nat.sqrt t : ℝ) ≤ Real.sqrt (t : ℝ) := by
    have hp : (0 : ℝ) ≤ Nat.sqrt t := by positivity
    nlinarith [Real.sq_sqrt htR, Real.sqrt_nonneg (t : ℝ)]
  have hroot1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast ht
  have hcost : ((8 * (Nat.sqrt t + 1) + 2 : ℕ) : ℝ) ≤ 18 * Real.sqrt (t : ℝ) := by
    push_cast
    linarith
  exact hw.trans (mul_le_mul_of_nonneg_right hcost (by positivity))

theorem source_central_pow (m : ℕ) (t : ℤ) (n : ℕ) :
    (central m t)^n = central m ((n : ℤ) * t) := by
  change (HilbertVertical.Z m t)^n = HilbertVertical.Z m ((n : ℤ) * t)
  exact HilbertVertical.Z_pow m t n

theorem central_mul_comm {m : ℕ} (t : ℤ) (g : Point m) :
    central m t * g = g * central m t := by
  ext i <;> simp [central] <;> ring

theorem representation_central_commute {m : ℕ}
    (ρ : Point m →* (V ≃ₗᵢ[ℝ] V)) (g : Point m) (t : ℤ) :
    Commute (ρ g) (ρ (central m t)) := by
  change ρ g * ρ (central m t) = ρ (central m t) * ρ g
  rw [← map_mul, ← map_mul, central_mul_comm]

/-- Concrete specialization to the actual right-regular Banach lp action. -/
theorem lp_heisenberg_central_displacement_sqrt_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : lp (fun _ : Point 1 => E) p) (t : ℕ) (ht : 1 ≤ t) :
    ‖rightRegular (G := Point 1) (E := E) p (central 1 (t : ℤ)) v - v‖ ≤ 18 * Real.sqrt (t : ℝ) *
      (‖rightRegular (G := Point 1) (E := E) p (Letter.xPos (0 : Fin 1)).value v - v‖ +
        ‖rightRegular (G := Point 1) (E := E) p (Letter.yPos (0 : Fin 1)).value v - v‖) :=
  heisenberg_central_displacement_sqrt_bound (V := lp (fun _ : Point 1 => E) p)
    (rightRegular (G := Point 1) (E := E) p) v t ht

#print axioms wordBall_displacement_le
#print axioms heisenberg_central_displacement_sqrt_bound
#print axioms source_central_pow
#print axioms representation_central_commute
#print axioms lp_heisenberg_central_displacement_sqrt_bound

end
end RicciVerification.BanachVertical
