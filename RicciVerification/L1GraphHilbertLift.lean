module

public import RicciVerification.L1HeisenbergGraph
public import RicciVerification.HilbertLocalizationEnergy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Genuine H3-to-H5 intrinsic-epigraph lifting. The actual H5 vertical
boundary count, summed over a finite base, is bounded in weighted ell2 by
the actual H3 slice horizontal squared energies. This is the elementary
Hilbert/Cauchy part of the Naor--Young intrinsic-graph argument (Section 5,
Proposition 41), proved here on the source integer lattice. No intrinsic
Lipschitz regularity, perimeter comparison, corona packing, or uniform
all-cut NY estimate is assumed as a theorem or concluded. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice RicciVerification.HilbertVertical

def realSlice (F : Point 1 →₀ ℤ) : Point 1 →₀ ℝ :=
  F.mapRange (fun z : ℤ => (z : ℝ)) (by simp)

@[simp] lemma realSlice_apply (F : Point 1 →₀ ℤ) (h : Point 1) :
    realSlice F h = (F h : ℝ) := rfl

lemma graphVerticalPerimeter_product (F : ℤ → Point 1 →₀ ℤ)
    (S : Finset (Point 1)) (I : Finset ℤ) (t : ℤ) :
    graphVerticalPerimeter (fun h y => F y h) (S.product I) t =
      ∑ y ∈ I, ∑ h ∈ S, |(F y (h * central 1 t) : ℝ)-F y h| := by
  rw [graphVerticalPerimeter_eq,Finset.product_eq_sprod,Finset.sum_product,Finset.sum_comm]

/-- The actual H5 epigraph vertical boundary has the exact Cauchy bound
by H3 slice central energies. Empty bases and arbitrary signed t occur. -/
theorem graphVerticalPerimeter_sq_le_slice_energy (F : ℤ → Point 1 →₀ ℤ)
    (S : Finset (Point 1)) (I : Finset ℤ) (t : ℤ) :
    (graphVerticalPerimeter (fun h y => F y h) (S.product I) t)^2 ≤
      ((S.card*I.card : ℕ) : ℝ) *
        ∑ y ∈ I, differenceEnergy (Z 1 t) (realSlice (F y)) := by
  classical
  rw [graphVerticalPerimeter_product]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (I.product S)
    (fun _ => (1 : ℝ)) (fun b => |(F b.1 (b.2 * central 1 t) : ℝ)-F b.1 b.2|)
  simp only [Finset.product_eq_sprod,one_mul,one_pow,Finset.sum_const,Finset.card_product,nsmul_eq_mul,
    mul_one,Finset.sum_product] at hC
  have henergy (y : ℤ) :
      (∑ h ∈ S, |(F y (h * central 1 t) : ℝ)-F y h|^2) ≤
        differenceEnergy (Z 1 t) (realSlice (F y)) := by
    have hb := sum_norm_sq_le_energy S
      (latticeShift (Z 1 t) (realSlice (F y))-realSlice (F y))
    simpa only [differenceEnergy,Finsupp.sub_apply,latticeShift_apply,
      realSlice_apply,Real.norm_eq_abs,Z,central] using hb
  have hsum := Finset.sum_le_sum (s := I) (fun y _ => henergy y)
  have hN : (0 : ℝ) ≤ ((S.card*I.card : ℕ) : ℝ) := by positivity
  calc
    _ ≤ ((I.card*S.card : ℕ) : ℝ) *
        ∑ y ∈ I, ∑ h ∈ S, |(F y (h * central 1 t) : ℝ)-F y h|^2 := hC
    _ = ((S.card*I.card : ℕ) : ℝ) *
        ∑ y ∈ I, ∑ h ∈ S, |(F y (h * central 1 t) : ℝ)-F y h|^2 := by rw [Nat.mul_comm I.card S.card]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hN

/-- The genuine finite H5 intrinsic-epigraph vertical estimate derived
from the already checked H3 Hilbert inequality. The coefficient is
absolute; all slice energies are actual source right translations. -/
theorem finite_graph_vertical_slice_bound (F : ℤ → Point 1 →₀ ℤ)
    (S : Finset (Point 1)) (I : Finset ℤ) (K : ℕ) :
    (∑ k ∈ Finset.Ioc 0 K,
      (graphVerticalPerimeter (fun h y => F y h) (S.product I) (k : ℤ))^2 / (k : ℝ)^2) ≤
      4608 * ((S.card*I.card : ℕ) : ℝ) *
        ∑ y ∈ I, (differenceEnergy (X (0 : Fin 1) 1) (realSlice (F y))+
          differenceEnergy (Y (0 : Fin 1) 1) (realSlice (F y))) := by
  classical
  let N : ℝ := ((S.card*I.card : ℕ) : ℝ)
  have hN : 0 ≤ N := by dsimp [N];positivity
  have hk (k : ℕ) :
      (graphVerticalPerimeter (fun h y => F y h) (S.product I) (k : ℤ))^2 / (k : ℝ)^2 ≤
        N * ∑ y ∈ I, verticalTerm (realSlice (F y)) k := by
    have hb := div_le_div_of_nonneg_right
      (graphVerticalPerimeter_sq_le_slice_energy F S I (k : ℤ)) (sq_nonneg (k : ℝ))
    simpa only [verticalTerm,N,Finset.sum_div,mul_div_assoc] using hb
  calc
    _ ≤ ∑ k ∈ Finset.Ioc 0 K, N * ∑ y ∈ I, verticalTerm (realSlice (F y)) k :=
      Finset.sum_le_sum fun k _ => hk k
    _ = N * ∑ y ∈ I, ∑ k ∈ Finset.Ioc 0 K, verticalTerm (realSlice (F y)) k := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ N * ∑ y ∈ I, 4608 *
        (differenceEnergy (X (0 : Fin 1) 1) (realSlice (F y))+
          differenceEnergy (Y (0 : Fin 1) 1) (realSlice (F y))) := by
      apply mul_le_mul_of_nonneg_left _ hN
      exact Finset.sum_le_sum fun y _ => finite_vertical_hilbert (realSlice (F y)) (0 : Fin 1) K
    _ = _ := by rw [←Finset.mul_sum];ring

#print axioms graphVerticalPerimeter_sq_le_slice_energy
#print axioms finite_graph_vertical_slice_bound

end
end RicciVerification.L1Perimeter
