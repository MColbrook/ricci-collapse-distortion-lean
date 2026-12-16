module

public import RicciVerification.HilbertVerticalParseval
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Actual finite central Fourier transform of lattice functions

The transformation groups the actual integer lattice coordinates into
horizontal coordinates and the central integer. Its norm identity is a
finite sum of the checked scalar Parseval identities. No Fourier transform
or Plancherel property is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory

namespace RicciVerification.HilbertVertical

noncomputable section

def circlePeriod : ℝ := 2 * Real.pi
instance circlePeriod_pos : Fact (0 < circlePeriod) := ⟨by dsimp [circlePeriod]; positivity⟩
abbrev FrequencyCircle := AddCircle circlePeriod

def energy {ι H : Type*} [NormedAddCommGroup H] (f : ι →₀ H) : ℝ :=
  f.sum (fun _ c => ‖c‖^2)

theorem energy_nonneg {ι H : Type*} [NormedAddCommGroup H] (f : ι →₀ H) :
    0 ≤ energy f := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_equivMapDomain {ι κ H : Type*} [NormedAddCommGroup H]
    (e : ι ≃ κ) (f : ι →₀ H) : energy (Finsupp.equivMapDomain e f) = energy f := by
  exact Finsupp.sum_equivMapDomain e f (fun _ c => ‖c‖^2)

def pointEquiv (m : ℕ) : Lattice.Point m ≃ HorizontalIndex m × ℤ where
  toFun h := ((h.x, h.y), h.z)
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv h := by cases h; rfl
  right_inv q := by rcases q with ⟨⟨x, y⟩, z⟩; rfl

def centralSlices {m : ℕ} (f : Lattice.Point m →₀ ℂ) : HorizontalIndex m →₀ (ℤ →₀ ℂ) :=
  (Finsupp.equivMapDomain (pointEquiv m) f).curry

@[simp] theorem centralSlices_apply {m : ℕ} (f : Lattice.Point m →₀ ℂ)
    (q : HorizontalIndex m) (z : ℤ) : centralSlices f q z = f ⟨q.1, q.2, z⟩ := rfl

theorem centralSlices_sub {m : ℕ} (f g : Lattice.Point m →₀ ℂ) (q : HorizontalIndex m) :
    centralSlices (f - g) q = centralSlices f q - centralSlices g q := by
  ext z
  simp

def latticeShift {m : ℕ} {H : Type*} [Zero H] (g : Lattice.Point m)
    (f : Lattice.Point m →₀ H) : Lattice.Point m →₀ H :=
  Finsupp.equivMapDomain (Equiv.mulRight g).symm f

@[simp] theorem latticeShift_apply {m : ℕ} {H : Type*} [Zero H]
    (g h : Lattice.Point m) (f : Lattice.Point m →₀ H) : latticeShift g f h = f (h * g) :=
  Finsupp.equivMapDomain_symm_apply _ _ _

def centralShift (c : ℤ) (a : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  Finsupp.equivMapDomain (Equiv.addRight c).symm a

@[simp] theorem centralShift_apply (c z : ℤ) (a : ℤ →₀ ℂ) :
    centralShift c a z = a (z + c) := Finsupp.equivMapDomain_symm_apply _ _ _

@[simp] theorem trigPolynomial_zero (T : ℝ) : trigPolynomial T 0 = 0 := by
  simp [trigPolynomial]

theorem trigPolynomial_sub (T : ℝ) (a b : ℤ →₀ ℂ) :
    trigPolynomial T (a - b) = trigPolynomial T a - trigPolynomial T b := by
  have he (c : ℤ →₀ ℂ) : trigPolynomial T c =
      Finsupp.linearCombination ℂ (AddCircle.fourier (T := T)) c := by
    rw [Finsupp.linearCombination_apply]
    rfl
  rw [he, he, he, map_sub]

def fourierFiber {m : ℕ} (f : Lattice.Point m →₀ ℂ) : C(FrequencyCircle, Vec (HorizontalIndex m)) :=
  (centralSlices f).sum fun q a =>
    { toFun := fun x => lp.single 2 q (trigPolynomial circlePeriod a x)
      continuous_toFun :=
        (lp.singleContinuousLinearMap ℂ (fun _ : HorizontalIndex m => ℂ) 2 q).continuous.comp
          (trigPolynomial circlePeriod a).continuous }

theorem fourierFiber_eq_sum {m : ℕ} (f : Lattice.Point m →₀ ℂ) (x : FrequencyCircle) :
    fourierFiber f x = ∑ q ∈ (centralSlices f).support,
      lp.single 2 q (trigPolynomial circlePeriod (centralSlices f q) x) := by
  classical
  simp only [fourierFiber, Finsupp.sum, ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  rfl

theorem fourierFiber_apply {m : ℕ} (f : Lattice.Point m →₀ ℂ)
    (x : FrequencyCircle) (q : HorizontalIndex m) :
    fourierFiber f x q = trigPolynomial circlePeriod (centralSlices f q) x := by
  classical
  rw [fourierFiber_eq_sum]
  simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_pi_single]
  by_cases hq : q ∈ (centralSlices f).support
  · simp [hq]
  · simp [hq, Finsupp.notMem_support_iff.mp hq]

theorem fourierFiber_norm_sq {m : ℕ} (f : Lattice.Point m →₀ ℂ) (x : FrequencyCircle) :
    ‖fourierFiber f x‖^2 =
      (centralSlices f).sum (fun _ a => ‖trigPolynomial circlePeriod a x‖^2) := by
  classical
  rw [fourierFiber_eq_sum]
  have h := lp.norm_sum_single (E := fun _ : HorizontalIndex m => ℂ)
    (p := 2) (by norm_num) (fun q => trigPolynomial circlePeriod (centralSlices f q) x)
      (centralSlices f).support
  norm_num at h
  exact h

theorem fourierFiber_sub {m : ℕ} (f g : Lattice.Point m →₀ ℂ) :
    fourierFiber (f - g) = fourierFiber f - fourierFiber g := by
  ext x q
  simp only [fourierFiber_apply, ContinuousMap.sub_apply, lp.coeFn_sub, Pi.sub_apply,
    centralSlices_sub, trigPolynomial_sub]

/-- Genuine finite central Parseval on the actual source integer lattice. -/
theorem central_parseval {m : ℕ} (f : Lattice.Point m →₀ ℂ) :
    (∫ x, ‖fourierFiber f x‖^2 ∂AddCircle.haarAddCircle) = energy f := by
  classical
  have hint (q : HorizontalIndex m) : Integrable
      (fun x : FrequencyCircle => ‖trigPolynomial circlePeriod (centralSlices f q) x‖^2)
        AddCircle.haarAddCircle :=
    ((trigPolynomial circlePeriod (centralSlices f q)).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [fourierFiber_norm_sq]
  change (∫ x, ∑ q ∈ (centralSlices f).support,
    ‖trigPolynomial circlePeriod (centralSlices f q) x‖^2 ∂AddCircle.haarAddCircle) = _
  rw [integral_finsetSum _ (fun q _ => hint q)]
  simp_rw [finite_parseval]
  change (centralSlices f).sum (fun _ a => energy a) = energy f
  rw [centralSlices]
  simp only [energy]
  rw [Finsupp.sum_curry_index]
  exact energy_equivMapDomain (pointEquiv m) f

#print axioms central_parseval

end
end RicciVerification.HilbertVertical
