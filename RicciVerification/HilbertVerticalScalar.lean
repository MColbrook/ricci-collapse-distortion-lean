module

public import RicciVerification.HilbertVerticalTransform
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! The genuine global vertical inequality for finitely supported scalar
lattice functions. The proof integrates the checked fiber inequality and
uses the actual finite central Parseval identity. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal
open MeasureTheory

namespace RicciVerification.HilbertVertical

noncomputable section

def differenceEnergy {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    (g : Lattice.Point m) (f : Lattice.Point m →₀ H) : ℝ :=
  energy (latticeShift g f - f)

def verticalTerm {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    (f : Lattice.Point m →₀ H) (k : ℕ) : ℝ :=
  differenceEnergy (Z m (k : ℤ)) f / (k : ℝ)^2

theorem verticalTerm_nonneg {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    (f : Lattice.Point m →₀ H) (k : ℕ) : 0 ≤ verticalTerm f k :=
  div_nonneg (energy_nonneg _) (sq_nonneg _)

/-- Finite vertical energy is bounded by the two actual horizontal energies,
with an absolute constant and no dependence on support size or `m`. -/
theorem finite_vertical_scalar {m : ℕ} (f : Lattice.Point m →₀ ℂ) (j : Fin m) (K : ℕ) :
    (∑ k ∈ Finset.Ioc 0 K, verticalTerm f k) ≤
      4608 * (differenceEnergy (X j 1) f + differenceEnergy (Y j 1) f) := by
  have hint (g : Lattice.Point m) : Integrable
      (fun x : FrequencyCircle => ‖fourierFiber (latticeShift g f - f) x‖^2)
        AddCircle.haarAddCircle :=
    ((fourierFiber (latticeShift g f - f)).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hleft : Integrable (fun x : FrequencyCircle =>
      ∑ k ∈ Finset.Ioc 0 K,
        ‖fourierFiber (latticeShift (Z m (k : ℤ)) f - f) x‖^2 / (k : ℝ)^2)
        AddCircle.haarAddCircle :=
    integrable_finsetSum _ (fun k _ => (hint (Z m (k : ℤ))).div_const _)
  have hright : Integrable (fun x : FrequencyCircle =>
      4608 * (‖fourierFiber (latticeShift (X j 1) f - f) x‖^2 +
        ‖fourierFiber (latticeShift (Y j 1) f - f) x‖^2)) AddCircle.haarAddCircle :=
    ((hint (X j 1)).add (hint (Y j 1))).const_mul _
  have hmain := integral_mono hleft hright (finite_vertical_pointwise f j K)
  rw [integral_finsetSum (Finset.Ioc 0 K)
    (fun (k : ℕ) _ => (hint (Z m (k : ℤ))).div_const ((k : ℝ)^2))] at hmain
  simp_rw [integral_div, central_parseval] at hmain
  rw [integral_const_mul, integral_add (hint (X j 1)) (hint (Y j 1)),
    central_parseval, central_parseval] at hmain
  exact hmain

theorem sum_range_verticalTerm {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    (f : Lattice.Point m →₀ H) (K : ℕ) :
    (∑ k ∈ Finset.range K, verticalTerm f (k + 1)) =
      ∑ k ∈ Finset.Ioc 0 K, verticalTerm f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le K)]

theorem scalar_vertical_summable {m : ℕ} (f : Lattice.Point m →₀ ℂ) (j : Fin m) :
    Summable (fun k : ℕ => verticalTerm f (k + 1)) := by
  apply summable_of_sum_range_le (fun k => verticalTerm_nonneg f (k + 1))
    (c := 4608 * (differenceEnergy (X j 1) f + differenceEnergy (Y j 1) f))
  intro K
  rw [sum_range_verticalTerm]
  exact finite_vertical_scalar f j K

/-- The appendix's genuine global scalar vertical-versus-horizontal inequality,
on the actual integer Heisenberg group, simultaneously for every coordinate. -/
theorem scalar_vertical_inequality {m : ℕ} (f : Lattice.Point m →₀ ℂ) (j : Fin m) :
    (∑' k : ℕ, verticalTerm f (k + 1)) ≤
      4608 * (differenceEnergy (X j 1) f + differenceEnergy (Y j 1) f) := by
  apply Real.tsum_le_of_sum_range_le (fun k => verticalTerm_nonneg f (k + 1))
  intro K
  rw [sum_range_verticalTerm]
  exact finite_vertical_scalar f j K

#print axioms finite_vertical_scalar
#print axioms scalar_vertical_inequality

end
end RicciVerification.HilbertVertical
