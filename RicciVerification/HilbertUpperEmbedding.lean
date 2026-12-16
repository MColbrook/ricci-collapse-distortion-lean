module

public import RicciVerification.HilbertUpperRelative
public import RicciVerification.HilbertUpperDyadic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The concrete Hilbert multiscale map, with actual Gaussian packet slots
and horizontal scalar slots combined in Mathlib's Hilbert `PiLp 2`. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open RicciVerification.HilbertVertical RicciVerification.Lattice
namespace RicciVerification.HilbertUpper
noncomputable section

abbrev UpperSlots (m n : ℕ) := Fin m ⊕ (Fin m ⊕ Fin (upperJ n + 1))
def UpperFiber (m n : ℕ) : UpperSlots m n → Type
  | Sum.inl _ => ℂ
  | Sum.inr (Sum.inl _) => ℂ
  | Sum.inr (Sum.inr _) => TensorHilbert m

instance upperFiberNormed (m n : ℕ) (i : UpperSlots m n) : NormedAddCommGroup (UpperFiber m n i) := by
  rcases i with i | (i | i) <;> dsimp [UpperFiber] <;> infer_instance
instance upperFiberNormedSpace (m n : ℕ) (i : UpperSlots m n) : NormedSpace ℂ (UpperFiber m n i) := by
  rcases i with i | (i | i) <;> dsimp [UpperFiber] <;> infer_instance
instance upperFiberInnerProduct (m n : ℕ) (i : UpperSlots m n) : InnerProductSpace ℂ (UpperFiber m n i) := by
  rcases i with i | (i | i) <;> dsimp [UpperFiber] <;> infer_instance
instance upperFiberComplete (m n : ℕ) (i : UpperSlots m n) : CompleteSpace (UpperFiber m n i) := by
  rcases i with i | (i | i) <;> dsimp [UpperFiber] <;> infer_instance

abbrev UpperTarget (m n : ℕ) := PiLp 2 (UpperFiber m n)
def upperMap {m : ℕ} (n : ℕ) (h : Point m) : UpperTarget m n :=
  WithLp.toLp 2 (fun i => match i with
    | Sum.inl j => ((h.x j : ℝ) : ℂ)
    | Sum.inr (Sum.inl j) => ((h.y j : ℝ) : ℂ)
    | Sum.inr (Sum.inr j) => ((sourceEpsilon n * (2 : ℝ)^j.val : ℝ) : ℂ) • packet ((2 : ℝ)^j.val) h)

@[simp] theorem upperMap_x {m : ℕ} (n : ℕ) (h : Point m) (j : Fin m) :
    upperMap n h (Sum.inl j) = ((h.x j : ℝ) : ℂ) := rfl
@[simp] theorem upperMap_y {m : ℕ} (n : ℕ) (h : Point m) (j : Fin m) :
    upperMap n h (Sum.inr (Sum.inl j)) = ((h.y j : ℝ) : ℂ) := rfl
@[simp] theorem upperMap_packet {m : ℕ} (n : ℕ) (h : Point m) (j : Fin (upperJ n + 1)) :
    upperMap n h (Sum.inr (Sum.inr j)) =
      ((sourceEpsilon n * (2 : ℝ)^j.val : ℝ) : ℂ) • packet ((2 : ℝ)^j.val) h := rfl

theorem upperMap_x_diff_norm {m : ℕ} (n : ℕ) (h k : Point m) (j : Fin m) :
    ‖(upperMap n h - upperMap n k) (Sum.inl j)‖ = |((h⁻¹ * k).x j : ℝ)| := by
  change ‖((h.x j : ℝ) : ℂ) - ((k.x j : ℝ) : ℂ)‖ = _
  rw [relative_x]
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sub_comm _ _

theorem upperMap_y_diff_norm {m : ℕ} (n : ℕ) (h k : Point m) (j : Fin m) :
    ‖(upperMap n h - upperMap n k) (Sum.inr (Sum.inl j))‖ = |((h⁻¹ * k).y j : ℝ)| := by
  change ‖((h.y j : ℝ) : ℂ) - ((k.y j : ℝ) : ℂ)‖ = _
  rw [relative_y]
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_sub_comm _ _

theorem upperMap_packet_diff_norm {m n : ℕ} (hn : 2 ≤ n) (h k : Point m)
    (j : Fin (upperJ n + 1)) :
    ‖(upperMap n h - upperMap n k) (Sum.inr (Sum.inr j))‖ =
      sourceEpsilon n * (2 : ℝ)^j.val * ‖packet ((2 : ℝ)^j.val) h - packet ((2 : ℝ)^j.val) k‖ := by
  have hE := sourceEpsilon_pos hn
  rw [PiLp.sub_apply, upperMap_packet, upperMap_packet, ← smul_sub, norm_smul]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ sourceEpsilon n * (2 : ℝ)^j.val)]

theorem upperMap_packet_control {m n : ℕ} (hn : 2 ≤ n) (h k : Point m)
    (j : Fin (upperJ n + 1)) :
    sourceEpsilon n * (2 : ℝ)^j.val * ‖packet ((2 : ℝ)^j.val) h - packet ((2 : ℝ)^j.val) k‖ ≤
      ‖upperMap n h - upperMap n k‖ := by
  have h := PiLp.norm_apply_le (upperMap n h - upperMap n k) (Sum.inr (Sum.inr j))
  simpa only [upperMap_packet_diff_norm hn] using h

theorem upperMap_horizontal_control {m : ℕ} (hm : m ≤ 2) (n : ℕ) (h k : Point m) :
    horizontalSize (realify (h⁻¹ * k)) ≤ 4 * ‖upperMap n h - upperMap n k‖ := by
  have hx (j : Fin m) : |((h⁻¹ * k).x j : ℝ)| ≤ ‖upperMap n h - upperMap n k‖ := by
    rw [← upperMap_x_diff_norm n h k j]
    exact PiLp.norm_apply_le _ _
  have hy (j : Fin m) : |((h⁻¹ * k).y j : ℝ)| ≤ ‖upperMap n h - upperMap n k‖ := by
    rw [← upperMap_y_diff_norm n h k j]
    exact PiLp.norm_apply_le _ _
  have hsx := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hx j)
  have hsy := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hy j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsx hsy
  have hEx := euclideanSize_le_sum_abs (fun j => ((h⁻¹ * k).x j : ℝ))
  have hEy := euclideanSize_le_sum_abs (fun j => ((h⁻¹ * k).y j : ℝ))
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hscaled := mul_le_mul_of_nonneg_right hmR (norm_nonneg (upperMap n h - upperMap n k))
  change euclideanSize (fun j => ((h⁻¹ * k).x j : ℝ)) +
    euclideanSize (fun j => ((h⁻¹ * k).y j : ℝ)) ≤ _
  nlinarith

theorem upperMap_norm_sq {m n : ℕ} (hn : 2 ≤ n) (h k : Point m) :
    ‖upperMap n h - upperMap n k‖^2 =
      (∑ i, ((h⁻¹ * k).x i : ℝ)^2) + (∑ i, ((h⁻¹ * k).y i : ℝ)^2) +
        (sourceEpsilon n)^2 *
          ∑ j : Fin (upperJ n + 1), (4 : ℝ)^j.val *
            ‖packet ((2 : ℝ)^j.val) h - packet ((2 : ℝ)^j.val) k‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fintype.sum_sum_type]
  simp_rw [upperMap_x_diff_norm, upperMap_y_diff_norm, upperMap_packet_diff_norm hn,
    sq_abs, mul_pow, dyadic_square]
  rw [Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem upperMap_profile_lower {m n : ℕ} (hm : m ≤ 2) (hn : 2 ≤ n)
    (h k : Point m) (hh : h ∈ wordBall m n) (hk : k ∈ wordBall m n) :
    horizontalSize (realify (h⁻¹ * k)) + sourceEpsilon n * Real.sqrt |((h⁻¹ * k).z : ℝ)| ≤
      140 * ‖upperMap n h - upperMap n k‖ := by
  have hH := upperMap_horizontal_control hm n h k
  have hH0 : 0 ≤ horizontalSize (realify (h⁻¹ * k)) :=
    add_nonneg (euclideanSize_nonneg _) (euclideanSize_nonneg _)
  have hE := sourceEpsilon_pos hn
  by_cases hz : (h⁻¹ * k).z = 0
  · simp only [hz, Int.cast_zero, abs_zero, Real.sqrt_zero, mul_zero, add_zero]
    nlinarith [norm_nonneg (upperMap n h - upperMap n k)]
  · have hb := wordBall_coordinate_bounds (wordBall_difference hh hk)
    have hzInt : |(h⁻¹ * k).z| ≤ 4 * (n : ℤ)^2 := by
      have ht := hb.2.2
      norm_num only [Nat.cast_mul, Nat.cast_ofNat] at ht
      nlinarith
    have hzn : |((h⁻¹ * k).z : ℝ)| ≤ 4 * (n : ℝ)^2 := by exact_mod_cast hzInt
    obtain ⟨j, hj, hgap⟩ := central_scale_in_range hn hz hzn
    let jj : Fin (upperJ n + 1) := ⟨j, Finset.mem_range.mp hj⟩
    have hp := upperMap_packet_control hn h k jj
    have hc := packet_difference_central_control hm (pow_pos (by norm_num : (0 : ℝ) < 2) j) h k
    rw [dyadic_square j] at hc
    have hgp := mul_le_mul_of_nonneg_left hgap hE.le
    have hcp := mul_le_mul_of_nonneg_left hc hE.le
    have heH := mul_le_mul_of_nonneg_right (sourceEpsilon_le_two hn) hH0
    change sourceEpsilon n * (2 : ℝ)^j * ‖packet ((2 : ℝ)^j) h - packet ((2 : ℝ)^j) k‖ ≤ _ at hp
    nlinarith

#print axioms upperMap_horizontal_control
#print axioms upperMap_norm_sq
#print axioms upperMap_profile_lower

end
end RicciVerification.HilbertUpper
