module

public import RicciVerification.HilbertVerticalScalar
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Arbitrary real Hilbert targets

The image of a finitely supported lattice function spans a finite-dimensional
subspace of its actual target. Checked orthonormal coordinates on that span
reduce the inequality to the scalar theorem, with the same absolute constant.
No finite-dimensional restriction is placed on the target itself. This uses
Mathlib's finite-span and orthonormal-basis proofs under Apache-2.0.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal

namespace RicciVerification.HilbertVertical

noncomputable section

section Coordinates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : Submodule ℝ H} {ι : Type*} [Fintype ι]

def scalarCoordinate (b : OrthonormalBasis ι ℝ U) (i : ι) (v : H) : ℂ :=
  (inner ℝ (b i : H) v : ℝ)

@[simp] theorem scalarCoordinate_zero (b : OrthonormalBasis ι ℝ U) (i : ι) :
    scalarCoordinate b i 0 = 0 := by simp [scalarCoordinate]

theorem scalarCoordinate_sub (b : OrthonormalBasis ι ℝ U) (i : ι) (v w : H) :
    scalarCoordinate b i (v - w) = scalarCoordinate b i v - scalarCoordinate b i w := by
  simp [scalarCoordinate, inner_sub_right]

def coordinateFunction {m : ℕ} (b : OrthonormalBasis ι ℝ U) (i : ι)
    (f : Lattice.Point m →₀ H) : Lattice.Point m →₀ ℂ :=
  f.mapRange (scalarCoordinate b i) (scalarCoordinate_zero b i)

@[simp] theorem coordinateFunction_apply {m : ℕ} (b : OrthonormalBasis ι ℝ U) (i : ι)
    (f : Lattice.Point m →₀ H) (q : Lattice.Point m) :
    coordinateFunction b i f q = scalarCoordinate b i (f q) := rfl

theorem coordinateFunction_difference {m : ℕ} (b : OrthonormalBasis ι ℝ U) (i : ι)
    (g : Lattice.Point m) (f : Lattice.Point m →₀ H) :
    coordinateFunction b i (latticeShift g f - f) =
      latticeShift g (coordinateFunction b i f) - coordinateFunction b i f := by
  ext q
  simp [scalarCoordinate_sub]

theorem scalarCoordinate_parseval (b : OrthonormalBasis ι ℝ U) (v : H) (hv : v ∈ U) :
    (∑ i, ‖scalarCoordinate b i v‖^2) = ‖v‖^2 := by
  have h := b.sum_sq_norm_inner_right (⟨v, hv⟩ : U)
  simpa only [scalarCoordinate, Complex.norm_real, Submodule.coe_inner,
    ← Submodule.norm_coe] using h

theorem coordinate_energy_parseval {m : ℕ} (b : OrthonormalBasis ι ℝ U)
    (g : Lattice.Point m →₀ H) (hg : ∀ q, g q ∈ U) :
    (∑ i, energy (coordinateFunction b i g)) = energy g := by
  classical
  have hi (i : ι) : energy (coordinateFunction b i g) =
      g.sum (fun _ v => ‖scalarCoordinate b i v‖^2) := by
    exact Finsupp.sum_mapRange_index (fun _ => by simp)
  simp_rw [hi]
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  exact scalarCoordinate_parseval b (g q) (hg q)

end Coordinates

/-- Finite vertical energy for an arbitrary real inner product target.
In particular this covers all real Hilbert targets, in any dimension. -/
theorem finite_vertical_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (f : Lattice.Point m →₀ H) (j : Fin m) (K : ℕ) :
    (∑ k ∈ Finset.Ioc 0 K, verticalTerm f k) ≤
      4608 * (differenceEnergy (X j 1) f + differenceEnergy (Y j 1) f) := by
  classical
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range f)
  letI : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ f.finite_range
  let b := stdOrthonormalBasis ℝ U
  have hf (q : Lattice.Point m) : f q ∈ U := Submodule.subset_span (Set.mem_range_self q)
  have hdiff (g q : Lattice.Point m) : (latticeShift g f - f) q ∈ U := by
    change f (q * g) - f q ∈ U
    exact U.sub_mem (hf (q * g)) (hf q)
  have hEnergy (g : Lattice.Point m) : differenceEnergy g f =
      ∑ i, differenceEnergy g (coordinateFunction b i f) := by
    have h := coordinate_energy_parseval b (latticeShift g f - f) (hdiff g)
    simpa only [differenceEnergy, coordinateFunction_difference] using h.symm
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    finite_vertical_scalar (coordinateFunction b i f) j K)
  have hleft : (∑ i, ∑ k ∈ Finset.Ioc 0 K, verticalTerm (coordinateFunction b i f) k) =
      ∑ k ∈ Finset.Ioc 0 K, verticalTerm f k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [verticalTerm]
    rw [hEnergy, Finset.sum_div]
  have hright : (∑ i, 4608 * (differenceEnergy (X j 1) (coordinateFunction b i f) +
        differenceEnergy (Y j 1) (coordinateFunction b i f))) =
      4608 * (differenceEnergy (X j 1) f + differenceEnergy (Y j 1) f) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hEnergy, ← hEnergy]
  rw [hleft, hright] at hs
  exact hs

theorem hilbert_vertical_summable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (f : Lattice.Point m →₀ H) (j : Fin m) :
    Summable (fun k : ℕ => verticalTerm f (k + 1)) := by
  apply summable_of_sum_range_le (fun k => verticalTerm_nonneg f (k + 1))
    (c := 4608 * (differenceEnergy (X j 1) f + differenceEnergy (Y j 1) f))
  intro K
  rw [sum_range_verticalTerm]
  exact finite_vertical_hilbert f j K

/-- Full global Hilbert vertical-versus-horizontal inequality in the source
appendix. The source sum over `k≥1` is indexed by `k+1 : ℕ`. The energies are
the actual sums of squared target distances under source right translations. -/
theorem global_hilbert_vertical_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (f : Lattice.Point m →₀ H) (j : Fin m) :
    (∑' k : ℕ, verticalTerm f (k + 1)) ≤
      4608 * (differenceEnergy (X j 1) f + differenceEnergy (Y j 1) f) := by
  apply Real.tsum_le_of_sum_range_le (fun k => verticalTerm_nonneg f (k + 1))
  intro K
  rw [sum_range_verticalTerm]
  exact finite_vertical_hilbert f j K

theorem energy_eq_tsum {ι H : Type*} [NormedAddCommGroup H] (f : ι →₀ H) :
    energy f = ∑' q, ‖f q‖^2 := by
  classical
  symm
  change (∑' q, ‖f q‖^2) = ∑ q ∈ f.support, ‖f q‖^2
  apply tsum_eq_sum
  intro q hq
  simp [Finsupp.notMem_support_iff.mp hq]

theorem differenceEnergy_eq_tsum {H : Type*} [NormedAddCommGroup H] {m : ℕ}
    (g : Lattice.Point m) (f : Lattice.Point m →₀ H) :
    differenceEnergy g f = ∑' q, ‖f (q * g) - f q‖^2 := by
  rw [differenceEnergy, energy_eq_tsum]
  apply tsum_congr
  intro q
  simp

/-- Source appendix inequality, with the actual group powers and actual
pointwise target norms displayed. Summability is included explicitly, so
the infinite-sum convention cannot make the inequality vacuous. -/
theorem source_hilbert_vertical_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m : ℕ} (f : Lattice.Point m →₀ H) (j : Fin m) :
    Summable (fun k : ℕ =>
      (∑' q : Lattice.Point m, ‖f (q * (Z m 1)^(k + 1)) - f q‖^2) /
        ((k + 1 : ℕ) : ℝ)^2) ∧
    (∑' k : ℕ,
      (∑' q : Lattice.Point m, ‖f (q * (Z m 1)^(k + 1)) - f q‖^2) /
        ((k + 1 : ℕ) : ℝ)^2) ≤
      4608 * ((∑' q : Lattice.Point m, ‖f (q * X j 1) - f q‖^2) +
        (∑' q : Lattice.Point m, ‖f (q * Y j 1) - f q‖^2)) := by
  constructor
  · simpa only [verticalTerm, differenceEnergy_eq_tsum, Z_pow, mul_one] using
      hilbert_vertical_summable f j
  · simpa only [verticalTerm, differenceEnergy_eq_tsum, Z_pow, mul_one] using
      global_hilbert_vertical_inequality f j

/-- The same actual inequality for either real or complex Hilbert targets,
by Mathlib's real restriction of the given inner product. -/
theorem source_rclike_hilbert_vertical_inequality {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {m : ℕ}
    (f : Lattice.Point m →₀ H) (j : Fin m) :
    Summable (fun k : ℕ =>
      (∑' q : Lattice.Point m, ‖f (q * (Z m 1)^(k + 1)) - f q‖^2) /
        ((k + 1 : ℕ) : ℝ)^2) ∧
    (∑' k : ℕ,
      (∑' q : Lattice.Point m, ‖f (q * (Z m 1)^(k + 1)) - f q‖^2) /
        ((k + 1 : ℕ) : ℝ)^2) ≤
      4608 * ((∑' q : Lattice.Point m, ‖f (q * X j 1) - f q‖^2) +
        (∑' q : Lattice.Point m, ‖f (q * Y j 1) - f q‖^2)) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact source_hilbert_vertical_inequality f j

#print axioms finite_vertical_hilbert
#print axioms hilbert_vertical_summable
#print axioms global_hilbert_vertical_inequality
#print axioms source_hilbert_vertical_inequality
#print axioms source_rclike_hilbert_vertical_inequality

end
end RicciVerification.HilbertVertical
