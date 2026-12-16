module

public import RicciVerification.HilbertUpperPacket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual finite-coordinate Gaussian tensors. `TauCeti.L2piMul`, its
coordinate linear maps, norm product and inner-product factorization are
reused from the pinned TauCeti revision, under Apache-2.0. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory RicciVerification.HilbertVertical

namespace RicciVerification.HilbertUpper

noncomputable section

abbrev TensorHilbert (m : ℕ) := Lp ℂ 2 (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))

def tensorPacket {m : ℕ} (x y : Fin m → ℝ) : TensorHilbert m :=
  TauCeti.L2piMul (fun i => onePacket (x i) (y i))

@[simp] theorem norm_tensorPacket {m : ℕ} (x y : Fin m → ℝ) : ‖tensorPacket x y‖ = 1 := by
  simp [tensorPacket]

theorem norm_tensor_sub_le_sum {ι : Type*} [Fintype ι] (F G : ι → LineHilbert)
    (hF : ∀ i, ‖F i‖ = 1) (hG : ∀ i, ‖G i‖ = 1) :
    ‖TauCeti.L2piMul F - TauCeti.L2piMul G‖ ≤ ∑ i, ‖F i - G i‖ := by
  classical
  let hybrid (s : Finset ι) (i : ι) := if i ∈ s then F i else G i
  have hunit (s : Finset ι) (i : ι) : ‖hybrid s i‖ = 1 := by
    dsimp [hybrid]
    split_ifs <;> first | exact hF i | exact hG i
  have hb (s : Finset ι) :
      ‖TauCeti.L2piMul (hybrid s) - TauCeti.L2piMul G‖ ≤ ∑ i ∈ s, ‖F i - G i‖ := by
    induction s using Finset.induction_on with
    | empty => simp [hybrid]
    | @insert i s hi ih =>
      have hnew : hybrid (insert i s) = Function.update (hybrid s) i (F i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [hybrid]
        · simp [hybrid, hj, Function.update_of_ne hj]
      have hold : hybrid s i = G i := by simp [hybrid, hi]
      have hupd : Function.update (hybrid s) i (G i) = hybrid s := by
        funext j
        by_cases hj : j = i
        · subst j; simp [hold]
        · simp [hj]
      have hdiff : TauCeti.L2piMul (hybrid (insert i s)) - TauCeti.L2piMul (hybrid s) =
          TauCeti.L2piMul (Function.update (hybrid s) i (F i - G i)) := by
        have he := map_sub (TauCeti.L2piMulSlot i (hybrid s)) (F i) (G i)
        simp only [TauCeti.L2piMulSlot_apply, hupd] at he
        rw [hnew]
        exact he.symm
      have hnorm : ‖TauCeti.L2piMul (hybrid (insert i s)) - TauCeti.L2piMul (hybrid s)‖ =
          ‖F i - G i‖ := by
        rw [hdiff, TauCeti.norm_L2piMul_update]
        simp [hunit]
      have ht : ‖TauCeti.L2piMul (hybrid (insert i s)) - TauCeti.L2piMul G‖ ≤
          ‖TauCeti.L2piMul (hybrid (insert i s)) - TauCeti.L2piMul (hybrid s)‖ +
            ‖TauCeti.L2piMul (hybrid s) - TauCeti.L2piMul G‖ := by
        simpa only [dist_eq_norm] using dist_triangle (TauCeti.L2piMul (hybrid (insert i s)))
          (TauCeti.L2piMul (hybrid s)) (TauCeti.L2piMul G)
      rw [hnorm] at ht
      rw [Finset.sum_insert hi]
      exact ht.trans (add_le_add (le_refl _) ih)
  simpa only [hybrid, Finset.mem_univ, ite_true] using hb Finset.univ

theorem tensorPacket_horizontal_bound {m : ℕ} (x y : Fin m → ℝ) :
    ‖tensorPacket x y - tensorPacket 0 0‖ ≤ (∑ i, |x i|) + ∑ i, |y i| := by
  have ht := norm_tensor_sub_le_sum (fun i => onePacket (x i) (y i)) (fun _ => onePacket 0 0)
    (fun i => norm_onePacket _ _) (fun _ => norm_onePacket _ _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => onePacket_horizontal_bound (x i) (y i))
  exact ht.trans (by simpa only [Finset.sum_add_distrib] using hs)

theorem prod_phase {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    (∏ i, phase (t i)) = phase (∑ i, t i) := by
  simp [phase, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

theorem tensorPacket_inner {m : ℕ} (x y x' y' : Fin m → ℝ) :
    inner ℂ (tensorPacket x y) (tensorPacket x' y') =
      phase (∑ i, (-(y' i - y i) * x i - (x' i - x i) * (y' i - y i) / 2)) *
        (Real.exp (-((∑ i, (x' i - x i)^2) + ∑ i, (y' i - y i)^2) / 4) : ℂ) := by
  classical
  rw [tensorPacket, tensorPacket, TauCeti.inner_L2piMul]
  simp_rw [onePacket_inner]
  rw [Finset.prod_mul_distrib, prod_phase, ← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]

def packet {m : ℕ} (L : ℝ) (h : Lattice.Point m) : TensorHilbert m :=
  phase ((h.z : ℝ) / L^2) •
    tensorPacket (fun i => (h.x i : ℝ) / L) (fun i => (h.y i : ℝ) / L)

@[simp] theorem norm_packet {m : ℕ} (L : ℝ) (h : Lattice.Point m) : ‖packet L h‖ = 1 := by
  simp [packet, norm_smul]

theorem packet_one (m : ℕ) (L : ℝ) : packet L (1 : Lattice.Point m) = tensorPacket 0 0 := by
  simp [packet] <;> rfl

/-- Source equation (7.2), for actual Gaussian tensors at the specified
scale. The spatial dilation is absorbed into the scaled coordinates. -/
theorem packet_horizontal_error {m : ℕ} (hm : m ≤ 2) {L : ℝ} (hL : 0 < L)
    (h : Lattice.Point m) :
    L * ‖packet L h - phase ((h.z : ℝ) / L^2) • packet L (1 : Lattice.Point m)‖ ≤
      2 * Lattice.horizontalSize (Lattice.realify h) := by
  rw [packet_one, packet, ← smul_sub, norm_smul, norm_phase, one_mul]
  have ht := tensorPacket_horizontal_bound (fun i => (h.x i : ℝ) / L) (fun i => (h.y i : ℝ) / L)
  have ht' := mul_le_mul_of_nonneg_left ht hL.le
  have hsumx : (∑ i, |(h.x i : ℝ) / L|) = (∑ i, |(h.x i : ℝ)|) / L := by
    simp only [abs_div, abs_of_pos hL, Finset.sum_div]
  have hsumy : (∑ i, |(h.y i : ℝ) / L|) = (∑ i, |(h.y i : ℝ)|) / L := by
    simp only [abs_div, abs_of_pos hL, Finset.sum_div]
  rw [hsumx, hsumy] at ht'
  have hcancel : L * ((∑ i, |(h.x i : ℝ)|) / L + (∑ i, |(h.y i : ℝ)|) / L) =
      (∑ i, |(h.x i : ℝ)|) + ∑ i, |(h.y i : ℝ)| := by field_simp <;> ring
  rw [hcancel] at ht'
  have hx := Lattice.sum_abs_le_card_euclideanSize (fun i => (h.x i : ℝ))
  have hy := Lattice.sum_abs_le_card_euclideanSize (fun i => (h.y i : ℝ))
  have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
  have hHx := Lattice.euclideanSize_nonneg (fun i => (h.x i : ℝ))
  have hHy := Lattice.euclideanSize_nonneg (fun i => (h.y i : ℝ))
  change _ ≤ 2 * (Lattice.euclideanSize (fun i => (h.x i : ℝ)) +
    Lattice.euclideanSize (fun i => (h.y i : ℝ)))
  nlinarith [mul_le_mul_of_nonneg_right hmR hHx, mul_le_mul_of_nonneg_right hmR hHy]

#print axioms norm_tensor_sub_le_sum
#print axioms tensorPacket_inner
#print axioms packet_horizontal_error

end
end RicciVerification.HilbertUpper
