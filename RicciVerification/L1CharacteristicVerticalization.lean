module

public import RicciVerification.L1NearVerticalPlanarApproximation
public import RicciVerification.L1CharacteristicCenterCovariance
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Far actual characteristic centers give actual vertical planar models.

Author: lean_reuse_review Codex AI, exclusively authorized to author this ONE
new mathematical leaf. Earlier characteristic-center, source affine/BCH,
product/Pi, planar, polygon/axis and NY/CK strategy participation is disclosed.
The author is excluded from independent review of these new bodies. The
initial draft is source-only. Any subsequent focused cached-import native
development checks are recorded separately; no owned-ancestor rebuild,
whole-closure axiom audit or Comparator result is asserted.

Reuse: the four actual coefficient choices and the exact finite planar strip
count are the separately credited mathematical_review implementation in
L1NearVerticalPlanarApproximation. The actual additive F=L+d, LEFT recentering
and characteristic-center covariance are source_inventory's separately
credited L1CharacteristicCenterCovariance. Those accepted modules are not
modified. Canonical finite-Pi/product metric APIs retain Jeremy Avigad,
Robert Y. Lewis, Johannes Hölzl, Mario Carneiro and Sébastien Gouëzel's
Apache 2.0 notices. Canonical finite pointwise actions retain Floris van Doorn
and Yaël Dillies' 2020 Apache 2.0 notice. Field/order and proof-producing
arithmetic APIs retain their original pinned Lean/Mathlib contributors.

The center norm is the ACTUAL ordinary product of finite-Pi sup norms.
If gamma!=0 and ||C||>=rho*R, one of the four horizontal coefficients has
absolute value >=|gamma|*rho*R/2>0. This fact is DERIVED, not an input.
The actual ratio is <=2/rho. The existing strip count therefore gives
  card(planar triangle vertical)/R^6 <=648/rho+81/R.

At an arbitrary integer anchor a, the effective coefficients are
alpha-gamma*a.y/2 and beta+gamma*a.x/2. The global vertical target is an
EXISTING symmetricPlanarBoxCut with central coefficient ZERO, those
horizontal coefficients, and constant d+gamma*tau(a). Its exact LEFT
recentered constant is F(a). No clipped artificial boundary is used as a
phase premise. Equality of the actual finite disagreement with a translated
original nearVerticalDisagreement pays the cardinal bound.

On integerBox(2r), center distance >=rho*r instead gives the exact bound
1296/rho+81/(2r). Gamma=0 gives EXACT zero disagreement even if every
horizontal coefficient vanishes. The final dichotomies apply to every
plane, with no vertical approximation conclusion or coefficient selection
assumed. They assert neither prevalence of the far-center case nor a
Carleson/corona/Naor--Young conclusion. No arbitrary real lattice rotation,
Euclidean/CC norm identity, raw-point metric or new global instance is used.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
open scoped BigOperators Pointwise symmDiff
namespace RicciVerification.L1CharacteristicVerticalization
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.HeisenbergCoordinateMeasure
open RicciVerification.L1OrientedPlaneStability
open RicciVerification.L1NearVerticalPlanarApproximation
open RicciVerification.L1CharacteristicCenterCovariance
attribute [local instance] Classical.propDecidable

theorem horizontal_norm_lt_of_coordinate_lt (u : HorizontalSpace 2) {s : ℝ}
    (hs : 0<s) (h : ∀j : Fin 2,|u.1 j|<s ∧ |u.2 j|<s) : ‖u‖<s := by
  have hx : dist u.1 (0 : CoordinateVector 2)<s := by
    apply (dist_pi_lt_iff hs).mpr
    intro j
    simpa only [Real.dist_eq,Pi.zero_apply,sub_zero] using (h j).1
  have hy : dist u.2 (0 : CoordinateVector 2)<s := by
    apply (dist_pi_lt_iff hs).mpr
    intro j
    simpa only [Real.dist_eq,Pi.zero_apply,sub_zero] using (h j).2
  have hu : dist u (0 : HorizontalSpace 2)<s := by
    rw [Prod.dist_eq]
    exact max_lt_iff.mpr ⟨hx,hy⟩
  simpa only [dist_zero_right] using hu

/-- A far product/Pi center DERIVES a large one of the four coefficients. -/
theorem exists_large_horizontalCoefficient
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma : ℝ) {R : ℕ}
    (hrho : 0<rho) (hR : 1≤R) (hg : gamma≠0)
    (hfar : rho*(R : ℝ)≤‖characteristicCenter alpha beta gamma‖) :
    ∃(side : Bool)(j : Fin 2),
      |gamma| *rho*(R : ℝ)/2≤|horizontalCoefficient alpha beta side j| := by
  have hr : (0 : ℝ)<(R : ℝ) := by exact_mod_cast (show 0<R by omega)
  have hscale : 0<rho*(R : ℝ) := mul_pos hrho hr
  have hgamma : 0< |gamma| := abs_pos.mpr hg
  by_contra hnone
  have hsmall (side : Bool) (j : Fin 2) :
      |horizontalCoefficient alpha beta side j|< |gamma| *rho*(R : ℝ)/2 :=
    lt_of_not_ge (fun hc => hnone ⟨side,j,hc⟩)
  have hcoordinates (j : Fin 2) :
      |(characteristicCenter alpha beta gamma).1 j|<rho*(R : ℝ) ∧
        |(characteristicCenter alpha beta gamma).2 j|<rho*(R : ℝ) := by
    have ha : |alpha j|< |gamma| *rho*(R : ℝ)/2 := hsmall false j
    have hb : |beta j|< |gamma| *rho*(R : ℝ)/2 := hsmall true j
    have hX : |(-2*beta j)/gamma|=2*|beta j|/|gamma| := by
      rw [abs_div,abs_mul]
      norm_num
    have hY : |(2*alpha j)/gamma|=2*|alpha j|/|gamma| := by
      rw [abs_div,abs_mul]
      norm_num
    constructor
    · change |(-2*beta j)/gamma|<rho*(R : ℝ)
      rw [hX]
      apply (div_lt_iff₀ hgamma).mpr
      nlinarith only [hb]
    · change |(2*alpha j)/gamma|<rho*(R : ℝ)
      rw [hY]
      apply (div_lt_iff₀ hgamma).mpr
      nlinarith only [ha]
  have hnorm := horizontal_norm_lt_of_coordinate_lt
    (characteristicCenter alpha beta gamma) hscale hcoordinates
  exact (not_lt_of_ge hfar) hnorm

theorem exists_large_horizontalCoefficient_and_ratio
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma : ℝ) {R : ℕ}
    (hrho : 0<rho) (hR : 1≤R) (hg : gamma≠0)
    (hfar : rho*(R : ℝ)≤‖characteristicCenter alpha beta gamma‖) :
    ∃(side : Bool)(j : Fin 2),
      horizontalCoefficient alpha beta side j≠0 ∧
      |gamma| *rho*(R : ℝ)/2≤|horizontalCoefficient alpha beta side j| ∧
      |gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|≤2/rho := by
  obtain ⟨side,j,hlarge⟩ :=
    exists_large_horizontalCoefficient rho alpha beta gamma hrho hR hg hfar
  have hr : (0 : ℝ)<(R : ℝ) := by exact_mod_cast (show 0<R by omega)
  have hgamma : 0< |gamma| := abs_pos.mpr hg
  have hpositive : 0< |horizontalCoefficient alpha beta side j| :=
    lt_of_lt_of_le (by positivity : 0< |gamma| *rho*(R : ℝ)/2) hlarge
  refine ⟨side,j,abs_pos.mp hpositive,hlarge,?_⟩
  apply (div_le_div_iff₀ hpositive hrho).mpr
  nlinarith only [hlarge]

theorem nearVertical_error_bound_of_far_center
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma d : ℝ) {R : ℕ}
    (hrho : 0<rho) (hR : 1≤R) (hg : gamma≠0)
    (hfar : rho*(R : ℝ)≤‖characteristicCenter alpha beta gamma‖) :
    ((nearVerticalDisagreement alpha beta gamma d R).card : ℝ)/(R : ℝ)^6≤
      648/rho+81/(R : ℝ) := by
  obtain ⟨side,j,ha,_hlarge,hratio⟩ :=
    exists_large_horizontalCoefficient_and_ratio rho alpha beta gamma hrho hR hg hfar
  have h := nearVerticalDisagreement_normalized_bound alpha beta gamma d hR side j ha
  have hterm : 324*|gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|≤648/rho := by
    calc
      _=324*(|gamma| *(R : ℝ)/|horizontalCoefficient alpha beta side j|) := by ring
      _≤324*(2/rho) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _=_ := by ring
  exact h.trans (add_le_add hterm le_rfl)

theorem unit_recenter_center_distance
    (alpha beta : Fin 2→ℝ) (gamma : ℝ) (hg : gamma≠0) (a : Point 2) :
    ‖characteristicCenter
      (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
      (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1) gamma‖=
        dist (characteristicCenter alpha beta gamma) (pointEquiv 2 (realify a)).1 := by
  have he := characteristicCenter_recenter alpha beta gamma hg
    (pointEquiv 2 (realify a)) (1 : ℝ) (by norm_num)
  have he' : characteristicCenter
      (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
      (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1) gamma=
        characteristicCenter alpha beta gamma-(pointEquiv 2 (realify a)).1 := by
    simpa only [recenterGamma,one_pow,one_mul,inv_one,one_smul] using he
  rw [he',dist_eq_norm]

/-- An exact finite-cut identity with the additive constant F(a). -/
theorem planarCut_left_recentered
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) (R : ℕ) :
    symmetricPlanarBoxCut alpha beta gamma d a R=
      a • symmetricPlanarBoxCut
        (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
        (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1)
        gamma (symmetricAffineValue alpha beta gamma d a) (1 : Point 2) R := by
  ext p
  obtain ⟨h,rfl⟩ := (Equiv.mulLeft a).surjective p
  simp only [Equiv.coe_mulLeft]
  simp only [Finset.mul_mem_smul_finset_iff,mem_symmetricPlanarBoxCut,one_smul]
  have he := source_affine_left_recenter alpha beta gamma d a h
  have he' : symmetricAffineValue alpha beta gamma d (a*h)=
      symmetricAffineValue
        (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
        (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1)
        gamma (symmetricAffineValue alpha beta gamma d a) h := by
    have hA : recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1=
        (fun j => alpha j-gamma*(a.y j : ℝ)/2) := by
      funext j
      change 1*(alpha j-gamma*(a.y j : ℝ)/2)=alpha j-gamma*(a.y j : ℝ)/2
      exact one_mul _
    have hB : recenterBeta beta gamma (pointEquiv 2 (realify a)) 1=
        (fun j => beta j+gamma*(a.x j : ℝ)/2) := by
      funext j
      change 1*(beta j+gamma*(a.x j : ℝ)/2)=beta j+gamma*(a.x j : ℝ)/2
      exact one_mul _
    rw [hA,hB]
    exact he
  rw [he']

theorem vertical_model_anchor_value
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) :
    symmetricAffineValue
      (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
      (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1)
      0 (d+gamma*((doubledSymmetricZ a : ℝ)/2)) a=
        symmetricAffineValue alpha beta gamma d a := by
  change
    (∑j : Fin 2,(1*(alpha j-gamma*(a.y j : ℝ)/2))*(a.x j : ℝ))+
      (∑j : Fin 2,(1*(beta j+gamma*(a.x j : ℝ)/2))*(a.y j : ℝ))+
      0*((doubledSymmetricZ a : ℝ)/2)+(d+gamma*((doubledSymmetricZ a : ℝ)/2))=
        (∑j : Fin 2,alpha j*(a.x j : ℝ))+(∑j : Fin 2,beta j*(a.y j : ℝ))+
          gamma*((doubledSymmetricZ a : ℝ)/2)+d
  simp only [Fin.sum_univ_two]
  ring

/-- This is an existing actual globally VERTICAL planar-box cut: gamma=0. -/
def anchoredVerticalModel
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) (R : ℕ) : Finset (Point 2) :=
  symmetricPlanarBoxCut
    (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
    (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1)
    0 (d+gamma*((doubledSymmetricZ a : ℝ)/2)) a R

theorem anchoredVerticalModel_eq_smul
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) (R : ℕ) :
    anchoredVerticalModel alpha beta gamma d a R=
      a • symmetricPlanarBoxCut
        (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
        (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1)
        0 (symmetricAffineValue alpha beta gamma d a) (1 : Point 2) R := by
  let A := recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1
  let B := recenterBeta beta gamma (pointEquiv 2 (realify a)) 1
  let c := d+gamma*((doubledSymmetricZ a : ℝ)/2)
  have h := planarCut_left_recentered A B 0 c a R
  have hv : symmetricAffineValue A B 0 c a=symmetricAffineValue alpha beta gamma d a :=
    vertical_model_anchor_value alpha beta gamma d a
  rw [hv] at h
  have hA : recenterAlpha A 0 (pointEquiv 2 (realify a)) 1=A := by
    funext j
    change 1*(A j-0*(pointEquiv 2 (realify a)).1.2 j/2)=A j
    ring
  have hB : recenterBeta B 0 (pointEquiv 2 (realify a)) 1=B := by
    funext j
    change 1*(B j+0*(pointEquiv 2 (realify a)).1.1 j/2)=B j
    ring
  rw [hA,hB] at h
  change symmetricPlanarBoxCut A B 0 c a R=_
  exact h

theorem anchoredVerticalModel_gamma_zero
    (alpha beta : Fin 2→ℝ) (d : ℝ) (a : Point 2) (R : ℕ) :
    anchoredVerticalModel alpha beta 0 d a R=symmetricPlanarBoxCut alpha beta 0 d a R := by
  have hA : recenterAlpha alpha 0 (pointEquiv 2 (realify a)) 1=alpha := by
    funext j
    change 1*(alpha j-0*(pointEquiv 2 (realify a)).1.2 j/2)=alpha j
    ring
  have hB : recenterBeta beta 0 (pointEquiv 2 (realify a)) 1=beta := by
    funext j
    change 1*(beta j+0*(pointEquiv 2 (realify a)).1.1 j/2)=beta j
    ring
  unfold anchoredVerticalModel
  rw [hA,hB]
  simp only [zero_mul,add_zero]

def anchoredDisagreement
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) (R : ℕ) : Finset (Point 2) :=
  symmetricPlanarBoxCut alpha beta gamma d a R∆anchoredVerticalModel alpha beta gamma d a R

theorem anchoredDisagreement_eq_smul
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) (R : ℕ) :
    anchoredDisagreement alpha beta gamma d a R=
      a • nearVerticalDisagreement
        (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
        (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1)
        gamma (symmetricAffineValue alpha beta gamma d a) R := by
  unfold anchoredDisagreement nearVerticalDisagreement
  rw [planarCut_left_recentered alpha beta gamma d a R,anchoredVerticalModel_eq_smul,
    ←Finset.smul_finset_symmDiff]

theorem anchoredDisagreement_card
    (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) (R : ℕ) :
    (anchoredDisagreement alpha beta gamma d a R).card=
      (nearVerticalDisagreement
        (recenterAlpha alpha gamma (pointEquiv 2 (realify a)) 1)
        (recenterBeta beta gamma (pointEquiv 2 (realify a)) 1)
        gamma (symmetricAffineValue alpha beta gamma d a) R).card := by
  rw [anchoredDisagreement_eq_smul]
  exact Finset.card_smul_finset a _

theorem anchoredDisagreement_gamma_zero
    (alpha beta : Fin 2→ℝ) (d : ℝ) (a : Point 2) (R : ℕ) :
    anchoredDisagreement alpha beta 0 d a R=∅ := by
  simp [anchoredDisagreement,anchoredVerticalModel_gamma_zero]

theorem anchored_error_bound_of_far_center
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) {R : ℕ}
    (hrho : 0<rho) (hR : 1≤R) (hg : gamma≠0)
    (hfar : rho*(R : ℝ)≤
      dist (characteristicCenter alpha beta gamma) (pointEquiv 2 (realify a)).1) :
    ((anchoredDisagreement alpha beta gamma d a R).card : ℝ)/(R : ℝ)^6≤
      648/rho+81/(R : ℝ) := by
  rw [anchoredDisagreement_card]
  apply nearVertical_error_bound_of_far_center rho _ _ gamma
    (symmetricAffineValue alpha beta gamma d a) hrho hR hg
  rw [unit_recenter_center_distance alpha beta gamma hg a]
  exact hfar

theorem anchored_error_bound_two_radius
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) {r : ℕ}
    (hrho : 0<rho) (hr : 1≤r) (hg : gamma≠0)
    (hfar : rho*(r : ℝ)≤
      dist (characteristicCenter alpha beta gamma) (pointEquiv 2 (realify a)).1) :
    ((anchoredDisagreement alpha beta gamma d a (2*r)).card : ℝ)/((2*r : ℕ) : ℝ)^6≤
      1296/rho+81/(2*(r : ℝ)) := by
  have hr2 : 1≤2*r := by omega
  have hrho2 : 0<rho/2 := by positivity
  have hscale : (rho/2)*((2*r : ℕ) : ℝ)=rho*(r : ℝ) := by
    push_cast
    ring
  have hfar' : (rho/2)*((2*r : ℕ) : ℝ)≤
      dist (characteristicCenter alpha beta gamma) (pointEquiv 2 (realify a)).1 := by
    rw [hscale]
    exact hfar
  have h := anchored_error_bound_of_far_center (rho/2) alpha beta gamma d a hrho2 hr2 hg hfar'
  have hconstant : 648/(rho/2)=1296/rho := by
    field_simp [hrho.ne'] <;> ring
  rw [hconstant] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

/-- Every model is either genuinely near its characteristic center or has the
constructed actual vertical approximation. Gamma=0 is exact in the second case. -/
theorem anchored_verticalization_dichotomy
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) {R : ℕ}
    (hrho : 0<rho) (hR : 1≤R) :
    dist (characteristicCenter alpha beta gamma) (pointEquiv 2 (realify a)).1<rho*(R : ℝ) ∨
      ((anchoredDisagreement alpha beta gamma d a R).card : ℝ)/(R : ℝ)^6≤
        648/rho+81/(R : ℝ) := by
  by_cases hg : gamma=0
  · right
    subst gamma
    rw [anchoredDisagreement_gamma_zero,Finset.card_empty,Nat.cast_zero,zero_div]
    exact add_nonneg (div_nonneg (by norm_num) hrho.le)
      (div_nonneg (by norm_num) (Nat.cast_nonneg R))
  · by_cases hnear :
        dist (characteristicCenter alpha beta gamma) (pointEquiv 2 (realify a)).1<rho*(R : ℝ)
    · exact Or.inl hnear
    · exact Or.inr (anchored_error_bound_of_far_center rho alpha beta gamma d a hrho hR hg
        (le_of_not_gt hnear))

theorem anchored_verticalization_two_radius_dichotomy
    (rho : ℝ) (alpha beta : Fin 2→ℝ) (gamma d : ℝ) (a : Point 2) {r : ℕ}
    (hrho : 0<rho) (hr : 1≤r) :
    dist (characteristicCenter alpha beta gamma) (pointEquiv 2 (realify a)).1<rho*(r : ℝ) ∨
      ((anchoredDisagreement alpha beta gamma d a (2*r)).card : ℝ)/((2*r : ℕ) : ℝ)^6≤
        1296/rho+81/(2*(r : ℝ)) := by
  have hr2 : 1≤2*r := by omega
  have hrho2 : 0<rho/2 := by positivity
  have h := anchored_verticalization_dichotomy (rho/2) alpha beta gamma d a hrho2 hr2
  have hscale : (rho/2)*((2*r : ℕ) : ℝ)=rho*(r : ℝ) := by
    push_cast
    ring
  have hconstant : 648/(rho/2)=1296/rho := by
    field_simp [hrho.ne'] <;> ring
  rw [hscale,hconstant] at h
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

end
end RicciVerification.L1CharacteristicVerticalization
end

#print axioms RicciVerification.L1CharacteristicVerticalization.horizontal_norm_lt_of_coordinate_lt
#print axioms RicciVerification.L1CharacteristicVerticalization.exists_large_horizontalCoefficient
#print axioms RicciVerification.L1CharacteristicVerticalization.exists_large_horizontalCoefficient_and_ratio
#print axioms RicciVerification.L1CharacteristicVerticalization.nearVertical_error_bound_of_far_center
#print axioms RicciVerification.L1CharacteristicVerticalization.unit_recenter_center_distance
#print axioms RicciVerification.L1CharacteristicVerticalization.planarCut_left_recentered
#print axioms RicciVerification.L1CharacteristicVerticalization.vertical_model_anchor_value
#print axioms RicciVerification.L1CharacteristicVerticalization.anchoredVerticalModel
#print axioms RicciVerification.L1CharacteristicVerticalization.anchoredVerticalModel_eq_smul
#print axioms RicciVerification.L1CharacteristicVerticalization.anchoredVerticalModel_gamma_zero
#print axioms RicciVerification.L1CharacteristicVerticalization.anchoredDisagreement
#print axioms RicciVerification.L1CharacteristicVerticalization.anchoredDisagreement_eq_smul
#print axioms RicciVerification.L1CharacteristicVerticalization.anchoredDisagreement_card
#print axioms RicciVerification.L1CharacteristicVerticalization.anchoredDisagreement_gamma_zero
#print axioms RicciVerification.L1CharacteristicVerticalization.anchored_error_bound_of_far_center
#print axioms RicciVerification.L1CharacteristicVerticalization.anchored_error_bound_two_radius
#print axioms RicciVerification.L1CharacteristicVerticalization.anchored_verticalization_dichotomy
#print axioms RicciVerification.L1CharacteristicVerticalization.anchored_verticalization_two_radius_dichotomy
