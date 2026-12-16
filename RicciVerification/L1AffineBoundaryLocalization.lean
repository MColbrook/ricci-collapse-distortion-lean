module

public import RicciVerification.L1AffinePhaseStability
public import RicciVerification.HilbertLocalization
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Actual affine boundary localization at a regular crossing

Author: Codex AI source_inventory, exclusively authorized to author this NEW
source-only draft. The two-endpoint argument follows the Primary's requested
mathematical route and reuses the author's separately credited affine-margin
draft. The author participated in upstream regular-boundary, word, phase and
classification planning/reviews and is excluded from independent complete-body
review of this new implementation. No Lean, native command, SSH, native log,
project helper, kernel or Comparator was run by the draft author.

An ACTUAL crossing has b in the original finite cut A and b*step.value outside
A, for any signed horizontal generator. Original SourceRegularThrough A B N,
1 <= r <= N and one finite error set on a region containing
leftWordBall b (r+1) imply
  |F(b)| <= affineWordVariation alpha beta gamma b (r+1).
The model phase is the INFINITE predicate 0 < F, with the actual symmetric
affine value and its signed BCH/characteristic quadratic variation.

The proof does not assume localization or phase constancy. A contrary strict
margin first derives constancy on the larger actual word ball. Actual word
concatenation puts ball(b*step,r) inside ball(b,r+1). The GENERIC existing
phase_stability is then applied at BOTH endpoints, at radius r, with the
SAME finite disagreement set and the SAME smallness B^6*error.card < r^6.
The second constancy condition is derived from the one large-ball phase;
no separate margin at b*step is required.

Regularity is used only at radius r. In particular r+1 <= N is NOT required.
Finite-box and finite-L1 specializations identify the error with the actual
clipped symmetricPlanarBoxCut on its containing ambient box. Its artificial
outer boundary is never inserted into the infinite model phase. A centered
box b*integerBox(r+1) is supplied using the actual proved word/box inclusion.

The actual unit-generator word, group cancellation, word concatenation and
box/regularity suppliers retain their separately recorded owned provenance.
The generic phase argument and finite cut-L1 identity are reused through
their exact existing theorem interfaces. Canonical finite filters, casts,
group arithmetic and natural-number proofs retain the pinned Lean/Mathlib
original contributors' Apache2 notices. No canonical source is copied or
edited.

This is a sufficient affine-value localization, without an asserted Euclidean
or CC distance to the model boundary. It supplies no small-boundary estimate,
strip-volume estimate, coherent stopping graph, corona or NY conclusion.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option Elab.async false
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1AffineBoundaryLocalization
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
attribute [local instance] Classical.propDecidable

/-- Actual noncommutative concatenation, with the original right generator. -/
theorem leftWordBall_right_letter_subset {m : ℕ} (b : Point m)
    (step : Letter m) (r : ℕ) :
    leftWordBall (b*step.value) r ⊆ leftWordBall b (r+1) := by
  intro x hx
  have hlocal := (mem_leftWordBall (b*step.value) x).mp hx
  have h := mul_mem_wordBall
    (RicciVerification.HilbertVertical.letter_mem_wordBall step) hlocal
  have he : step.value*((b*step.value)⁻¹*x)=b⁻¹*x := by
    simp only [mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  rw [he] at h
  apply (mem_leftWordBall b x).mpr
  exact wordBall_mono (by omega : 1+r ≤ r+1) h

theorem right_letter_mem_leftWordBall_succ {m : ℕ} (b : Point m)
    (step : Letter m) (r : ℕ) :
    b*step.value ∈ leftWordBall b (r+1) := by
  apply (mem_leftWordBall b (b*step.value)).mpr
  simpa only [inv_mul_cancel_left] using
    wordBall_mono (by omega : 1 ≤ r+1)
      (RicciVerification.HilbertVertical.letter_mem_wordBall step)

/-- One original regularity window and one finite model error localize an
actual crossing. The larger ball is used for geometry, not for regularity. -/
theorem sourceRegularThrough_affine_crossing_localization
    {A T : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hstep : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hcontain : leftWordBall b (r+1) ⊆ T)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card < r^6) :
    |symmetricAffineValue alpha beta gamma d b| ≤
      affineWordVariation alpha beta gamma b (r+1) := by
  classical
  by_contra hnot
  have hmargin : affineWordVariation alpha beta gamma b (r+1) <
      |symmetricAffineValue alpha beta gamma d b| := lt_of_not_ge hnot
  let P : Point 2 → Prop := fun x => 0 < symmetricAffineValue alpha beta gamma d x
  have hbig : ∀x∈leftWordBall b (r+1),P x ↔ P b :=
    symmetricAffineValue_phase_on_leftWordBall alpha beta gamma d b (r+1) hmargin
  have hbase : leftWordBall b r ⊆ leftWordBall b (r+1) := by
    intro x hx
    exact (mem_leftWordBall b x).mpr
      (wordBall_mono (Nat.le_succ r) ((mem_leftWordBall b x).mp hx))
  have hend : leftWordBall (b*step.value) r ⊆ leftWordBall b (r+1) :=
    leftWordBall_right_letter_subset b step r
  have hstepBig : b*step.value∈leftWordBall b (r+1) :=
    right_letter_mem_leftWordBall_succ b step r
  have hbad (x : Point 2) (hx : x∈leftWordBall b (r+1))
      (hdiff : ¬((x∈A) ↔ P x)) :
      x∈affineDisagreement A T alpha beta gamma d :=
    (mem_affineDisagreement A T alpha beta gamma d x).mpr ⟨hcontain hx,hdiff⟩
  have hbAgreement : b∈A ↔ P b :=
    sourceRegularThrough_phase_stability
      (D:=affineDisagreement A T alpha beta gamma d)
      hreg b hr hrN P
      (fun x hx => hbig x (hbase hx))
      (fun x hx hdiff => hbad x (hbase hx) hdiff) hsmall
  have hstepAgreement : b*step.value∈A ↔ P (b*step.value) :=
    sourceRegularThrough_phase_stability
      (D:=affineDisagreement A T alpha beta gamma d)
      hreg (b*step.value) hr hrN P
      (fun x hx => (hbig x (hend hx)).trans ((hbig (b*step.value) hstepBig).symm))
      (fun x hx hdiff => hbad x (hend hx) hdiff) hsmall
  have hbModel : P b := hbAgreement.mp hb
  have hstepModel : P (b*step.value) := (hbig (b*step.value) hstepBig).mpr hbModel
  exact hstep (hstepAgreement.mpr hstepModel)

theorem sourceRegularThrough_affine_crossing_box_localization
    {A : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hstep : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ) (a : Point 2) (R : ℕ)
    (hcontain : leftWordBall b (r+1) ⊆ a • integerBox 2 R)
    (hsmall : B^6*((A∆symmetricPlanarBoxCut alpha beta gamma d a R)∩
      (a • integerBox 2 R)).card < r^6) :
    |symmetricAffineValue alpha beta gamma d b| ≤
      affineWordVariation alpha beta gamma b (r+1) := by
  apply sourceRegularThrough_affine_crossing_localization hreg b step hb hstep hr hrN
    alpha beta gamma d hcontain
  rw [affineDisagreement_eq_box_symmDiff]
  exact hsmall

theorem sourceRegularThrough_affine_crossing_box_l1_localization
    {A : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hstep : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ) (a : Point 2) (R : ℕ)
    (hcontain : leftWordBall b (r+1) ⊆ a • integerBox 2 R)
    (hsmall : (B : ℝ)^6*
      (∑x∈a • integerBox 2 R,
        |cutIndicator A x-cutIndicator (symmetricPlanarBoxCut alpha beta gamma d a R) x|) <
      (r : ℝ)^6) :
    |symmetricAffineValue alpha beta gamma d b| ≤
      affineWordVariation alpha beta gamma b (r+1) := by
  have hcard : (B : ℝ)^6*
      ((affineDisagreement A (a • integerBox 2 R) alpha beta gamma d).card : ℝ) <
        (r : ℝ)^6 := by
    rw [affineDisagreement_box_card_eq_l1]
    exact hsmall
  have hnat : B^6*(affineDisagreement A (a • integerBox 2 R) alpha beta gamma d).card <
      r^6 := by
    exact_mod_cast hcard
  exact sourceRegularThrough_affine_crossing_localization hreg b step hb hstep hr hrN
    alpha beta gamma d hcontain hnat

/-- Fully constructed containing box; no extra containment or larger-horizon
regularity hypothesis is supplied. -/
theorem sourceRegularThrough_affine_crossing_centered_box_localization
    {A : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hstep : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hsmall : B^6*((A∆symmetricPlanarBoxCut alpha beta gamma d b (r+1))∩
      (b • integerBox 2 (r+1))).card < r^6) :
    |symmetricAffineValue alpha beta gamma d b| ≤
      affineWordVariation alpha beta gamma b (r+1) := by
  exact sourceRegularThrough_affine_crossing_box_localization hreg b step hb hstep hr hrN
    alpha beta gamma d b (r+1) (source_integer_box_geometry b (by omega : 1 ≤ r+1)).1 hsmall

theorem sourceRegularThrough_affine_crossing_centered_box_l1_localization
    {A : Finset (Point 2)} {B N r : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hstep : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ)
    (hsmall : (B : ℝ)^6*
      (∑x∈b • integerBox 2 (r+1),
        |cutIndicator A x-cutIndicator
          (symmetricPlanarBoxCut alpha beta gamma d b (r+1)) x|) < (r : ℝ)^6) :
    |symmetricAffineValue alpha beta gamma d b| ≤
      affineWordVariation alpha beta gamma b (r+1) := by
  exact sourceRegularThrough_affine_crossing_box_l1_localization hreg b step hb hstep hr hrN
    alpha beta gamma d b (r+1) (source_integer_box_geometry b (by omega : 1 ≤ r+1)).1 hsmall

end
end RicciVerification.L1AffineBoundaryLocalization
end

#print axioms RicciVerification.L1AffineBoundaryLocalization.leftWordBall_right_letter_subset
#print axioms RicciVerification.L1AffineBoundaryLocalization.right_letter_mem_leftWordBall_succ
#print axioms RicciVerification.L1AffineBoundaryLocalization.sourceRegularThrough_affine_crossing_localization
#print axioms RicciVerification.L1AffineBoundaryLocalization.sourceRegularThrough_affine_crossing_box_localization
#print axioms RicciVerification.L1AffineBoundaryLocalization.sourceRegularThrough_affine_crossing_box_l1_localization
#print axioms RicciVerification.L1AffineBoundaryLocalization.sourceRegularThrough_affine_crossing_centered_box_localization
#print axioms RicciVerification.L1AffineBoundaryLocalization.sourceRegularThrough_affine_crossing_centered_box_l1_localization
