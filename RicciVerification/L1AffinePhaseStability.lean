module

public import RicciVerification.L1RegularBoundaryPacking
public import RicciVerification.L1PlanarVerticalBands
public import RicciVerification.L1IntegerBoxGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Actual affine margins and regular-cut phase agreement on LEFT word balls

Author: Codex AI agent source_inventory, exclusively authorized to author
this NEW source-only draft. The author participated in earlier source reviews,
regular-boundary and phase-stability planning, symmetric-coordinate and
classification research, and separately credited authored bridges. The author
is excluded from independent complete-body review of this new implementation.
No Lean, native command, SSH, native log, helper or Comparator was run by the
draft author. Primary elaboration/checking and independent reviews are separate.

The model is the INFINITE predicate
  0 < symmetricAffineValue alpha beta gamma d p.
It uses the actual doubled symmetric coordinate 2*z-sum(x*y). For x=a*h,
the actual group product gives the coefficients
  alpha_j-gamma*a.y_j/2, beta_j+gamma*a.x_j/2
on h.x_j,h.y_j, together with gamma*z_sym(h). Thus the BCH cross term at
the signed center is retained. Actual length-s word-coordinate bounds give
|z_sym(h)| <= 2*s^2 in H5. The sufficient variation bound is consequently
  s*(sum |alpha_j-gamma*a.y_j/2| + sum |beta_j+gamma*a.x_j/2|)
    + 2*|gamma| *s^2.
The quadratic term remains at characteristic centers. The central coefficient
may be positive, negative or zero; no coefficient or center sign is assumed.

A strict value margin larger than that DERIVED bound proves constant model
phase on the actual closed LEFT word ball. The existing
sourceRegularThrough_phase_stability then converts the original four
SourceRegularThrough clauses and a genuine finite disagreement count
B^6*error.card < s^6 into membership agreement at the center, for 1<=s<=N.

Finite error may be measured on ANY specified containing finite region.
For a translated integer box it is identified exactly with the symmetric
difference from the actual symmetricPlanarBoxCut, and with the existing
finite cut-L1 sum. Clipping is used only to RECORD error on that ambient
box: its artificial outer boundary is never part of the infinite phase
or of the margin condition. Actual word-ball/box containment is reused.

This is a sufficient fixed-scale margin bridge, not an equivalence with
distance to a plane in a CC metric, not a uniform strip-volume theorem,
not bad-profile preservation, a corona decomposition, or the NY conclusion.
No classification, phase-constancy identity, or desired phase agreement is
assumed. The horizon N and original coefficient B are unchanged.

Owned group, doubled-symmetric-coordinate, planar-band and box/regularity
suppliers retain their recorded Primary, mathematical_review and
lean_reuse_review provenance. Canonical finite sum/absolute-value inequalities
retain Johannes Hölzl's 2017 Mathlib Apache2 notice in
Mathlib.Algebra.Order.BigOperators.Group.Finset and its original contributors.
Other finite-sum suppliers retain their original contributors' notices. Absolute-value/order algebra retains Jeremy Avigad, Leonardo
de Moura, Mario Carneiro, Johannes Hoelzl and the original contributors.
Proof-producing ring normalization retains Mario Carneiro, Aurelien Saue,
Anne Baanen and the original Mathlib authors' Apache2 notices. No canonical
source is copied or edited.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
open Finset
open scoped BigOperators Pointwise symmDiff
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice
attribute [local instance] Classical.propDecidable

def affineWordVariation (alpha beta : Fin 2 -> ℝ) (gamma : ℝ)
    (a : Point 2) (s : ℕ) : ℝ :=
  (s : ℝ)*((∑j : Fin 2,|alpha j-gamma*(a.y j : ℝ)/2|)+
    (∑j : Fin 2,|beta j+gamma*(a.x j : ℝ)/2|))+
    2*|gamma| *(s : ℝ)^2

theorem affineWordVariation_nonneg (alpha beta : Fin 2 -> ℝ) (gamma : ℝ)
    (a : Point 2) (s : ℕ) :
    0<=affineWordVariation alpha beta gamma a s := by
  unfold affineWordVariation
  exact add_nonneg
    (mul_nonneg (Nat.cast_nonneg s)
      (add_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg _))
        (Finset.sum_nonneg (fun j _ => abs_nonneg _))))
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg gamma)) (sq_nonneg _))

theorem affineWordVariation_central_zero (alpha beta : Fin 2 -> ℝ)
    (a : Point 2) (s : ℕ) :
    affineWordVariation alpha beta 0 a s=
      (s : ℝ)*((∑j : Fin 2,|alpha j|)+(∑j : Fin 2,|beta j|)) := by
  simp [affineWordVariation]

theorem affineWordVariation_characteristic (alpha beta : Fin 2 -> ℝ)
    (gamma : ℝ) (a : Point 2) (s : ℕ)
    (halpha : ∀j,alpha j=gamma*(a.y j : ℝ)/2)
    (hbeta : ∀j,beta j= -(gamma*(a.x j : ℝ)/2)) :
    affineWordVariation alpha beta gamma a s=2*|gamma| *(s : ℝ)^2 := by
  have hx : (∑j : Fin 2,|alpha j-gamma*(a.y j : ℝ)/2|)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [halpha j]
    simp
  have hy : (∑j : Fin 2,|beta j+gamma*(a.x j : ℝ)/2|)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hbeta j]
    simp
  unfold affineWordVariation
  rw [hx,hy]
  ring

/-- Exact LEFT product expansion, retaining the signed BCH cross term. -/
theorem symmetricAffineValue_mul_sub (alpha beta : Fin 2 -> ℝ)
    (gamma d : ℝ) (a h : Point 2) :
    symmetricAffineValue alpha beta gamma d (a*h)-
        symmetricAffineValue alpha beta gamma d a=
      (∑j : Fin 2,(alpha j-gamma*(a.y j : ℝ)/2)*(h.x j : ℝ))+
      (∑j : Fin 2,(beta j+gamma*(a.x j : ℝ)/2)*(h.y j : ℝ))+
      gamma*((doubledSymmetricZ h : ℝ)/2) := by
  simp only [symmetricAffineValue,doubledSymmetricZ_mul,mul_x,mul_y,
    Fin.sum_univ_two]
  push_cast
  ring

theorem symmetricCentral_abs_le_wordBall {s : ℕ} {h : Point 2}
    (hh : h∈wordBall 2 s) :
    |(doubledSymmetricZ h : ℝ)/2|<=2*(s : ℝ)^2 := by
  have hb := wordBall_coordinate_bounds hh
  have hx (j : Fin 2) : |(h.x j : ℝ)|<=(s : ℝ) := by
    exact_mod_cast hb.1 j
  have hy (j : Fin 2) : |(h.y j : ℝ)|<=(s : ℝ) := by
    exact_mod_cast hb.2.1 j
  have hz : |(h.z : ℝ)|<=(s : ℝ)^2 := by
    exact_mod_cast hb.2.2
  have hp (j : Fin 2) :
      |(h.x j : ℝ)*(h.y j : ℝ)|<=(s : ℝ)^2 := by
    rw [abs_mul]
    calc
      _<=(s : ℝ)*(s : ℝ) :=
        mul_le_mul (hx j) (hy j) (abs_nonneg _) (Nat.cast_nonneg s)
      _=_ := by ring
  have hs :
      |(h.x 0 : ℝ)*(h.y 0 : ℝ)+(h.x 1 : ℝ)*(h.y 1 : ℝ)|<=
        2*(s : ℝ)^2 := by
    calc
      _<=|(h.x 0 : ℝ)*(h.y 0 : ℝ)|+|(h.x 1 : ℝ)*(h.y 1 : ℝ)| :=
        abs_add_le _ _
      _<=(s : ℝ)^2+(s : ℝ)^2 := add_le_add (hp 0) (hp 1)
      _=_ := by ring
  have he : (doubledSymmetricZ h : ℝ)/2=(h.z : ℝ)-
      ((h.x 0 : ℝ)*(h.y 0 : ℝ)+(h.x 1 : ℝ)*(h.y 1 : ℝ))/2 := by
    simp only [doubledSymmetricZ,Fin.sum_univ_two]
    push_cast
    ring
  have hhalf :
      |((h.x 0 : ℝ)*(h.y 0 : ℝ)+(h.x 1 : ℝ)*(h.y 1 : ℝ))/2|<=
        (s : ℝ)^2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    linarith only [hs]
  rw [he]
  calc
    _<=|(h.z : ℝ)|+
        |((h.x 0 : ℝ)*(h.y 0 : ℝ)+(h.x 1 : ℝ)*(h.y 1 : ℝ))/2| := by
      simpa only [Real.norm_eq_abs] using
        norm_sub_le (h.z : ℝ)
          (((h.x 0 : ℝ)*(h.y 0 : ℝ)+(h.x 1 : ℝ)*(h.y 1 : ℝ))/2)
    _<=(s : ℝ)^2+(s : ℝ)^2 := add_le_add hz hhalf
    _=_ := by ring

theorem symmetricAffineValue_variation_mul_le (alpha beta : Fin 2 -> ℝ)
    (gamma d : ℝ) (a : Point 2) {s : ℕ} {h : Point 2}
    (hh : h∈wordBall 2 s) :
    |symmetricAffineValue alpha beta gamma d (a*h)-
        symmetricAffineValue alpha beta gamma d a|<=
      affineWordVariation alpha beta gamma a s := by
  have hb := wordBall_coordinate_bounds hh
  have hx (j : Fin 2) : |(h.x j : ℝ)|<=(s : ℝ) := by
    exact_mod_cast hb.1 j
  have hy (j : Fin 2) : |(h.y j : ℝ)|<=(s : ℝ) := by
    exact_mod_cast hb.2.1 j
  have hsum (u v : Fin 2 -> ℝ) (hv : ∀j,|v j|<=(s : ℝ)) :
      |∑j : Fin 2,u j*v j|<=(s : ℝ)*(∑j : Fin 2,|u j|) := by
    calc
      _<=∑j : Fin 2,|u j*v j| := Finset.abs_sum_le_sum_abs _ _
      _<=∑j : Fin 2,|u j| *(s : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      _=_ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hX := hsum (fun j => alpha j-gamma*(a.y j : ℝ)/2)
    (fun j => (h.x j : ℝ)) hx
  have hY := hsum (fun j => beta j+gamma*(a.x j : ℝ)/2)
    (fun j => (h.y j : ℝ)) hy
  have hZ : |gamma*((doubledSymmetricZ h : ℝ)/2)|<=
      2*|gamma| *(s : ℝ)^2 := by
    rw [abs_mul]
    calc
      _<=|gamma| *(2*(s : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (symmetricCentral_abs_le_wordBall hh) (abs_nonneg _)
      _=_ := by ring
  rw [symmetricAffineValue_mul_sub]
  calc
    _<=|(∑j : Fin 2,(alpha j-gamma*(a.y j : ℝ)/2)*(h.x j : ℝ))|+
        |(∑j : Fin 2,(beta j+gamma*(a.x j : ℝ)/2)*(h.y j : ℝ))|+
        |gamma*((doubledSymmetricZ h : ℝ)/2)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _<=(s : ℝ)*(∑j : Fin 2,|alpha j-gamma*(a.y j : ℝ)/2|)+
        (s : ℝ)*(∑j : Fin 2,|beta j+gamma*(a.x j : ℝ)/2|)+
        2*|gamma| *(s : ℝ)^2 := add_le_add (add_le_add hX hY) hZ
    _=_ := by unfold affineWordVariation; ring

theorem symmetricAffineValue_variation_leftWordBall_le
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ) (a : Point 2)
    {s : ℕ} {x : Point 2} (hx : x∈leftWordBall a s) :
    |symmetricAffineValue alpha beta gamma d x-
        symmetricAffineValue alpha beta gamma d a|<=
      affineWordVariation alpha beta gamma a s := by
  have hh := (mem_leftWordBall a x).mp hx
  have hv := symmetricAffineValue_variation_mul_le alpha beta gamma d a hh
  simpa only [mul_inv_cancel_left] using hv

/-- Sufficient value margin, proved from variation on the actual LEFT ball. -/
theorem symmetricAffineValue_phase_on_leftWordBall
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ) (a : Point 2) (s : ℕ)
    (hmargin : affineWordVariation alpha beta gamma a s<
      |symmetricAffineValue alpha beta gamma d a|) :
    ∀x∈leftWordBall a s,
      (0<symmetricAffineValue alpha beta gamma d x ↔
        0<symmetricAffineValue alpha beta gamma d a) := by
  intro x hx
  have hv := abs_le.mp
    (symmetricAffineValue_variation_leftWordBall_le alpha beta gamma d a hx)
  by_cases ha : 0<symmetricAffineValue alpha beta gamma d a
  · rw [abs_of_pos ha] at hmargin
    have hpos : 0<symmetricAffineValue alpha beta gamma d x := by
      linarith only [hv.1,hmargin]
    exact iff_of_true hpos ha
  · have hnonpos := le_of_not_gt ha
    rw [abs_of_nonpos hnonpos] at hmargin
    have hneg : symmetricAffineValue alpha beta gamma d x<0 := by
      linarith only [hv.2,hmargin]
    exact iff_of_false (not_lt_of_ge hneg.le) ha

/-- Finite error against the infinite model, with no clipped-boundary phase. -/
def affineDisagreement (A T : Finset (Point 2)) (alpha beta : Fin 2 -> ℝ)
    (gamma d : ℝ) : Finset (Point 2) :=
  T.filter (fun x => ¬(x∈A ↔ 0<symmetricAffineValue alpha beta gamma d x))

theorem mem_affineDisagreement (A T : Finset (Point 2))
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ) (x : Point 2) :
    x∈affineDisagreement A T alpha beta gamma d ↔
      x∈T ∧ ¬(x∈A ↔ 0<symmetricAffineValue alpha beta gamma d x) := by
  classical
  simp only [affineDisagreement,Finset.mem_filter]

/-- The finite error on an actual ambient box is exactly the known error
against its actual clipped planar cut, restricted to that same box. -/
theorem affineDisagreement_eq_box_symmDiff (A : Finset (Point 2))
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ) (b : Point 2) (R : ℕ) :
    affineDisagreement A (b • integerBox 2 R) alpha beta gamma d=
      ((A∆symmetricPlanarBoxCut alpha beta gamma d b R)∩(b • integerBox 2 R)) := by
  classical
  ext x
  simp only [mem_affineDisagreement,Finset.mem_inter,Finset.mem_symmDiff,
    mem_symmetricPlanarBoxCut]
  tauto

theorem affineDisagreement_box_card_eq_l1 (A : Finset (Point 2))
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ) (b : Point 2) (R : ℕ) :
    ((affineDisagreement A (b • integerBox 2 R) alpha beta gamma d).card : ℝ)=
      ∑x∈b • integerBox 2 R,
        |cutIndicator A x-cutIndicator (symmetricPlanarBoxCut alpha beta gamma d b R) x| := by
  rw [affineDisagreement_eq_box_symmDiff]
  exact (cut_l1_on_eq_disagreement_card A
    (symmetricPlanarBoxCut alpha beta gamma d b R) (b • integerBox 2 R)).symm

/-- Genuine phase agreement from the original regularity and a DERIVED margin. -/
theorem sourceRegularThrough_affine_phase_agreement
    {A T : Finset (Point 2)} {B N s : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2)
    (hs : 1<=s) (hsN : s<=N)
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ)
    (hcontain : leftWordBall a s⊆T)
    (hmargin : affineWordVariation alpha beta gamma a s<
      |symmetricAffineValue alpha beta gamma d a|)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card<s^6) :
    a∈A ↔ 0<symmetricAffineValue alpha beta gamma d a := by
  classical
  apply sourceRegularThrough_phase_stability hreg a hs hsN
    (fun x => 0<symmetricAffineValue alpha beta gamma d x)
    (symmetricAffineValue_phase_on_leftWordBall alpha beta gamma d a s hmargin)
    (D:=affineDisagreement A T alpha beta gamma d)
  · intro x hx hbad
    exact (mem_affineDisagreement A T alpha beta gamma d x).mpr
      ⟨hcontain hx,hbad⟩
  · exact hsmall

theorem sourceRegularThrough_affine_box_phase_agreement
    {A : Finset (Point 2)} {B N s : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2)
    (hs : 1<=s) (hsN : s<=N)
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ) (b : Point 2) (R : ℕ)
    (hcontain : leftWordBall a s⊆b • integerBox 2 R)
    (hmargin : affineWordVariation alpha beta gamma a s<
      |symmetricAffineValue alpha beta gamma d a|)
    (hsmall : B^6*((A∆symmetricPlanarBoxCut alpha beta gamma d b R)∩
      (b • integerBox 2 R)).card<s^6) :
    a∈A ↔ 0<symmetricAffineValue alpha beta gamma d a := by
  apply sourceRegularThrough_affine_phase_agreement hreg a hs hsN
    alpha beta gamma d hcontain hmargin
  rw [affineDisagreement_eq_box_symmDiff]
  exact hsmall

theorem sourceRegularThrough_affine_box_l1_agreement
    {A : Finset (Point 2)} {B N s : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2)
    (hs : 1<=s) (hsN : s<=N)
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ) (b : Point 2) (R : ℕ)
    (hcontain : leftWordBall a s⊆b • integerBox 2 R)
    (hmargin : affineWordVariation alpha beta gamma a s<
      |symmetricAffineValue alpha beta gamma d a|)
    (hsmall : (B : ℝ)^6*
      (∑x∈b • integerBox 2 R,
        |cutIndicator A x-cutIndicator (symmetricPlanarBoxCut alpha beta gamma d b R) x|)<
      (s : ℝ)^6) :
    a∈A ↔ 0<symmetricAffineValue alpha beta gamma d a := by
  have hcard : (B : ℝ)^6*
      ((affineDisagreement A (b • integerBox 2 R) alpha beta gamma d).card : ℝ)<
        (s : ℝ)^6 := by
    rw [affineDisagreement_box_card_eq_l1]
    exact hsmall
  have hnat : B^6*(affineDisagreement A (b • integerBox 2 R) alpha beta gamma d).card<s^6 := by
    exact_mod_cast hcard
  exact sourceRegularThrough_affine_phase_agreement hreg a hs hsN
    alpha beta gamma d hcontain hmargin hnat

/-- A completely instantiated containing box, using the actual existing
word-ball/coordinate-box inclusion, rather than a new geometric premise. -/
theorem sourceRegularThrough_affine_centered_box_phase_agreement
    {A : Finset (Point 2)} {B N s : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2)
    (hs : 1<=s) (hsN : s<=N)
    (alpha beta : Fin 2 -> ℝ) (gamma d : ℝ)
    (hmargin : affineWordVariation alpha beta gamma a s<
      |symmetricAffineValue alpha beta gamma d a|)
    (hsmall : B^6*((A∆symmetricPlanarBoxCut alpha beta gamma d a s)∩
      (a • integerBox 2 s)).card<s^6) :
    a∈A ↔ 0<symmetricAffineValue alpha beta gamma d a := by
  exact sourceRegularThrough_affine_box_phase_agreement hreg a hs hsN
    alpha beta gamma d a s (source_integer_box_geometry a hs).1 hmargin hsmall

end
end RicciVerification.L1Perimeter
end

#print axioms RicciVerification.L1Perimeter.affineWordVariation
#print axioms RicciVerification.L1Perimeter.affineWordVariation_nonneg
#print axioms RicciVerification.L1Perimeter.affineWordVariation_central_zero
#print axioms RicciVerification.L1Perimeter.affineWordVariation_characteristic
#print axioms RicciVerification.L1Perimeter.symmetricAffineValue_mul_sub
#print axioms RicciVerification.L1Perimeter.symmetricCentral_abs_le_wordBall
#print axioms RicciVerification.L1Perimeter.symmetricAffineValue_variation_mul_le
#print axioms RicciVerification.L1Perimeter.symmetricAffineValue_variation_leftWordBall_le
#print axioms RicciVerification.L1Perimeter.symmetricAffineValue_phase_on_leftWordBall
#print axioms RicciVerification.L1Perimeter.affineDisagreement
#print axioms RicciVerification.L1Perimeter.mem_affineDisagreement
#print axioms RicciVerification.L1Perimeter.affineDisagreement_eq_box_symmDiff
#print axioms RicciVerification.L1Perimeter.affineDisagreement_box_card_eq_l1
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_affine_phase_agreement
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_affine_box_phase_agreement
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_affine_box_l1_agreement
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_affine_centered_box_phase_agreement
