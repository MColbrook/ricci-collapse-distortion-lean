module

public import RicciVerification.HilbertUpperTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The constructed Gaussian packet has pair norm determined by the
actual relative Heisenberg element. This proves the covariance needed by
the finite multiscale embedding, rather than assuming a representation
identity or a wave-packet bound. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory RicciVerification.HilbertVertical
namespace RicciVerification.HilbertUpper
noncomputable section

def coefficient {m : ℕ} (L : ℝ) (h : Lattice.Point m) : ℂ :=
  phase ((h.z : ℝ) / L^2 - (∑ i, ((h.x i : ℝ) / L) * ((h.y i : ℝ) / L)) / 2) *
    (Real.exp (-((∑ i, ((h.x i : ℝ) / L)^2) + ∑ i, ((h.y i : ℝ) / L)^2) / 4) : ℂ)

theorem packet_inner_raw {m : ℕ} (L : ℝ) (h k : Lattice.Point m) :
    inner ℂ (packet L h) (packet L k) =
      phase (-(h.z : ℝ) / L^2 + (k.z : ℝ) / L^2 +
        ∑ i, (-((k.y i : ℝ) / L - (h.y i : ℝ) / L) * ((h.x i : ℝ) / L) -
          ((k.x i : ℝ) / L - (h.x i : ℝ) / L) * ((k.y i : ℝ) / L - (h.y i : ℝ) / L) / 2)) *
        (Real.exp (-((∑ i, ((k.x i : ℝ) / L - (h.x i : ℝ) / L)^2) +
          ∑ i, ((k.y i : ℝ) / L - (h.y i : ℝ) / L)^2) / 4) : ℂ) := by
  rw [packet, packet, inner_smul_left, inner_smul_right, tensorPacket_inner]
  rw [conj_phase]
  rw [show -(h.z : ℝ) / L^2 = -((h.z : ℝ) / L^2) by ring]
  rw [phase_add, phase_add]
  ring

theorem relative_x {m : ℕ} (h k : Lattice.Point m) (i : Fin m) :
    ((h⁻¹ * k).x i : ℝ) = (k.x i : ℝ) - (h.x i : ℝ) := by
  simp only [Lattice.mul_x, Lattice.inv_x, Int.cast_add, Int.cast_neg]
  ring

theorem relative_y {m : ℕ} (h k : Lattice.Point m) (i : Fin m) :
    ((h⁻¹ * k).y i : ℝ) = (k.y i : ℝ) - (h.y i : ℝ) := by
  simp only [Lattice.mul_y, Lattice.inv_y, Int.cast_add, Int.cast_neg]
  ring

theorem relative_z {m : ℕ} (h k : Lattice.Point m) :
    ((h⁻¹ * k).z : ℝ) = -(h.z : ℝ) + (k.z : ℝ) +
      ∑ i, ((h.x i : ℝ) * (h.y i : ℝ) - (h.x i : ℝ) * (k.y i : ℝ)) := by
  simp only [Lattice.mul_z, Lattice.inv_z, Lattice.inv_x, Int.cast_add, Int.cast_neg,
    Int.cast_sum, Int.cast_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

theorem relative_phase {m : ℕ} {L : ℝ} (hL : 0 < L) (h k : Lattice.Point m) :
    ((h⁻¹ * k).z : ℝ) / L^2 -
      (∑ i, (((h⁻¹ * k).x i : ℝ) / L) * (((h⁻¹ * k).y i : ℝ) / L)) / 2 =
      -(h.z : ℝ) / L^2 + (k.z : ℝ) / L^2 +
        ∑ i, (-((k.y i : ℝ) / L - (h.y i : ℝ) / L) * ((h.x i : ℝ) / L) -
          ((k.x i : ℝ) / L - (h.x i : ℝ) / L) * ((k.y i : ℝ) / L - (h.y i : ℝ) / L) / 2) := by
  have hx (i : Fin m) : ((h⁻¹ * k).x i : ℝ) / L = (k.x i : ℝ) / L - (h.x i : ℝ) / L := by
    rw [relative_x, sub_div]
  have hy (i : Fin m) : ((h⁻¹ * k).y i : ℝ) / L = (k.y i : ℝ) / L - (h.y i : ℝ) / L := by
    rw [relative_y, sub_div]
  have hc (i : Fin m) : ((h.x i : ℝ) * (h.y i : ℝ) - (h.x i : ℝ) * (k.y i : ℝ)) / L^2 =
      -((k.y i : ℝ) / L - (h.y i : ℝ) / L) * ((h.x i : ℝ) / L) := by
    field_simp
    <;> ring
  rw [relative_z, add_div, add_div, neg_div, Finset.sum_div]
  simp_rw [hx, hy, hc]
  rw [Finset.sum_div, add_sub_assoc, ← Finset.sum_sub_distrib]

theorem packet_inner {m : ℕ} {L : ℝ} (hL : 0 < L) (h k : Lattice.Point m) :
    inner ℂ (packet L h) (packet L k) = coefficient L (h⁻¹ * k) := by
  rw [packet_inner_raw, coefficient, relative_phase hL]
  simp_rw [relative_x, relative_y, sub_div]

theorem packet_distance_sq {m : ℕ} {L : ℝ} (hL : 0 < L) (h k : Lattice.Point m) :
    ‖packet L h - packet L k‖^2 = 2 - 2 * (coefficient L (h⁻¹ * k)).re := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_packet, norm_packet, packet_inner hL, RCLike.re_to_complex]
  ring

theorem packet_relative_norm {m : ℕ} {L : ℝ} (hL : 0 < L) (h k : Lattice.Point m) :
    ‖packet L h - packet L k‖ = ‖packet L (h⁻¹ * k) - packet L (1 : Lattice.Point m)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = 2 - 2 * (coefficient L (h⁻¹ * k)).re := packet_distance_sq hL h k
    _ = ‖packet L (1 : Lattice.Point m) - packet L (h⁻¹ * k)‖^2 := by
      rw [packet_distance_sq hL, inv_one, one_mul]
    _ = _ := by rw [norm_sub_rev]

theorem packet_center_norm {m : ℕ} (L z : ℝ) :
    ‖phase z • packet L (1 : Lattice.Point m) - packet L (1 : Lattice.Point m)‖ = ‖phase z - 1‖ := by
  rw [show phase z • packet L (1 : Lattice.Point m) - packet L (1 : Lattice.Point m) =
    (phase z - 1) • packet L (1 : Lattice.Point m) by simp [sub_smul]]
  rw [norm_smul, norm_packet, mul_one]

theorem packet_difference_upper {m : ℕ} (hm : m ≤ 2) {L : ℝ} (hL : 0 < L)
    (h k : Lattice.Point m) :
    L * ‖packet L h - packet L k‖ ≤ 2 * Lattice.horizontalSize (Lattice.realify (h⁻¹ * k)) +
      L * ‖phase (((h⁻¹ * k).z : ℝ) / L^2) - 1‖ := by
  rw [packet_relative_norm hL]
  have ht : ‖packet L (h⁻¹ * k) - packet L (1 : Lattice.Point m)‖ ≤
      ‖packet L (h⁻¹ * k) - phase (((h⁻¹ * k).z : ℝ) / L^2) • packet L (1 : Lattice.Point m)‖ +
        ‖phase (((h⁻¹ * k).z : ℝ) / L^2) • packet L (1 : Lattice.Point m) -
          packet L (1 : Lattice.Point m)‖ := by
    simpa only [dist_eq_norm] using dist_triangle (packet L (h⁻¹ * k))
      (phase (((h⁻¹ * k).z : ℝ) / L^2) • packet L (1 : Lattice.Point m))
      (packet L (1 : Lattice.Point m))
  rw [packet_center_norm] at ht
  have hw := packet_horizontal_error hm hL (h⁻¹ * k)
  have hmul := mul_le_mul_of_nonneg_left ht hL.le
  nlinarith

theorem packet_difference_central_control {m : ℕ} (hm : m ≤ 2) {L : ℝ} (hL : 0 < L)
    (h k : Lattice.Point m) :
    L * ‖phase (((h⁻¹ * k).z : ℝ) / L^2) - 1‖ ≤
      2 * Lattice.horizontalSize (Lattice.realify (h⁻¹ * k)) + L * ‖packet L h - packet L k‖ := by
  rw [packet_relative_norm hL]
  have ht : ‖phase (((h⁻¹ * k).z : ℝ) / L^2) • packet L (1 : Lattice.Point m) -
      packet L (1 : Lattice.Point m)‖ ≤
      ‖phase (((h⁻¹ * k).z : ℝ) / L^2) • packet L (1 : Lattice.Point m) - packet L (h⁻¹ * k)‖ +
        ‖packet L (h⁻¹ * k) - packet L (1 : Lattice.Point m)‖ := by
    simpa only [dist_eq_norm] using dist_triangle
      (phase (((h⁻¹ * k).z : ℝ) / L^2) • packet L (1 : Lattice.Point m))
      (packet L (h⁻¹ * k)) (packet L (1 : Lattice.Point m))
  rw [packet_center_norm, norm_sub_rev
    (phase (((h⁻¹ * k).z : ℝ) / L^2) • packet L (1 : Lattice.Point m)) (packet L (h⁻¹ * k))] at ht
  have hw := packet_horizontal_error hm hL (h⁻¹ * k)
  have hmul := mul_le_mul_of_nonneg_left ht hL.le
  nlinarith

#print axioms packet_inner
#print axioms packet_relative_norm
#print axioms packet_difference_upper
#print axioms packet_difference_central_control

end
end RicciVerification.HilbertUpper
