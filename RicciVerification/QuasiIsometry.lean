module

public import RicciVerification.Definitions

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separated configurations obstruct quasi-isometric embeddings

Supporting arguments for `ricci-collapse-and-distortion.tex`, lines 93--98,
and the proof of Theorems 1.1 and 1.3, lines 931--941. These are abstract
metric-space arguments. They do not construct the paper's manifolds or
establish its finite-configuration distortion lower bounds.

The definitions use one common positive scale for every pair in a set.
Only canonical Mathlib metric/filter infrastructure and proof-producing
algebraic tactics are reused.
-/

@[expose] public section

namespace RicciVerification

open Filter

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A quasi-isometric pair at distance at least `2 * A * B` satisfies
the multiplicative bounds used in the paper. The assertion also holds
on the diagonal, so a distinctness hypothesis is unnecessary. -/
theorem quasiIsometry_pair_bounds (f : X → Y) {A B : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) {x y : X}
    (hsep : 2 * A * B ≤ dist x y)
    (hlower : dist x y / A - B ≤ dist (f x) (f y))
    (hupper : dist (f x) (f y) ≤ A * dist x y + B) :
    dist x y / (2 * A) ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 2 * A * dist x y := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hscaled : dist x y ≤ (dist (f x) (f y) + B) * A :=
    (div_le_iff₀ hApos).mp (by linarith)
  have hBdist : B ≤ dist x y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hB]
  have hdist_nonneg : 0 ≤ dist x y := dist_nonneg
  have hdistA : dist x y ≤ A * dist x y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) hdist_nonneg]
  constructor
  · apply (div_le_iff₀ (show 0 < 2 * A by linarith)).mpr
    nlinarith
  · linarith

/-- On a set separated at scale `2 * A * B`, a quasi-isometric embedding
has distortion at most `4 * A ^ 2`, as asserted in the paper. -/
theorem quasiIsometry_distortion_on (f : X → Y) {A B : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (E : Set X)
    (hqi : ∀ x y, dist x y / A - B ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ A * dist x y + B)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → 2 * A * B ≤ dist x y) :
    HasDistortionAtMostOn f E (4 * A ^ 2) := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have htwoApos : 0 < 2 * A := by linarith
  have hfactor : 4 * A ^ 2 * (2 * A)⁻¹ = 2 * A := by
    field_simp [hApos.ne']
    <;> ring
  refine ⟨(2 * A)⁻¹, inv_pos.mpr htwoApos, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    simp
  · have hp := quasiIsometry_pair_bounds f hA hB
      (hsep x hx y hy hxy) (hqi x y).1 (hqi x y).2
    constructor
    · simpa only [div_eq_mul_inv, mul_comm] using hp.1
    · simpa only [hfactor] using hp.2

/-- An abstract obstruction criterion. If sets become uniformly separated
and every embedding of each set into `Y` has a distortion lower bound
tending to infinity, then there is no quasi-isometric embedding into `Y`.

The separation and distortion hypotheses are explicit obligations. This
theorem does not claim that the paper's configurations satisfy them.
Finiteness is unnecessary for this implication. -/
theorem separation_distortion_obstruction (E : ℕ → Set X) (lower : ℕ → ℝ)
    (hsep : ∀ R : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ E n, ∀ y ∈ E n, x ≠ y → R ≤ dist x y)
    (hdiv : Tendsto lower atTop atTop)
    (hlower : ∀ n (f : X → Y) (D : ℝ),
      HasDistortionAtMostOn f (E n) D → lower n ≤ D) :
    ¬ ∃ (f : X → Y) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, dist x y / A - B ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ A * dist x y + B := by
  rintro ⟨f, A, B, hA, hB, hqi⟩
  have hlarge : ∀ᶠ n in atTop, 4 * A ^ 2 < lower n :=
    hdiv.eventually (eventually_gt_atTop (4 * A ^ 2))
  obtain ⟨n, hsepn, hlarge_n⟩ := ((hsep (2 * A * B)).and hlarge).exists
  have hbound := quasiIsometry_distortion_on f hA hB (E n) hqi hsepn
  exact (not_le_of_gt hlarge_n) (hlower n f (4 * A ^ 2) hbound)

end RicciVerification
