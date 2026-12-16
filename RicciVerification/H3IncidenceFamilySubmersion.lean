module

public import RicciVerification.H3IncidenceRuledSurface
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual full-family ranks for the H3 incidence construction.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these bodies
and is excluded from independent body review. The primary-authored
H3HorizontalIncidenceChart, informed by the separately credited Reuse derivation,
and the separately credited ruled-surface draft supply their actual formulas.

A common LEFT translation moves both reference lines and shifts their first
parameters. The rational incidence denominator and discriminant are unchanged.
The actual second parameter shifts by the same amount, so ruled evaluation
commutes with this common left translation. On the resulting three-parameter
curve, evaluation is RIGHT multiplication by the old evaluated point. Its
derivative is the actual invertible triangular shear constructed below.
The chain rule therefore derives surjectivity of the full family derivative.

The full ruled family is a strict submersion whenever its actual denominator
is nonzero; no discriminant or lambda restriction is needed for this family
rank. The actual line-evaluation family is a strict submersion everywhere.
No family-rank, determinant, intersection-chart or phase-coverage hypothesis
is assumed. These suppliers do not themselves construct the intersection
maps required by SurfaceLineMassTransfer or prove classification/Naor--Young.

The geometry is motivated by Cheeger--Kleiner arXiv:0907.3295v2, Lemmas 5.7/5.10.
Canonical product calculus and linear-equivalence interfaces retain their
pinned Mathlib Apache 2.0 notices, including Jeremy Avigad, Sebastien Gouezel,
Yury Kudryashov, Gabriel Ebner, Floris van Doorn and Eric Wieser.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
namespace RicciVerification.H3IncidenceFamilySubmersion
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3IncidenceRuledSurface

abbrev FamilyParameter := PairTime×ℝ
abbrev LineParameter := LineData×ℝ

def translateLine (p : CoordinatePoint) (l : LineData) : LineData :=
  (l.1,(p.1.2+l.2.1-l.1*p.1.1,
    p.2+l.2.2+p.1.1*l.2.1-l.1*p.1.1^2/2))

def translatePair (p : CoordinatePoint) (pair : LineData×LineData) : LineData×LineData :=
  (translateLine p pair.1,translateLine p pair.2)

def familyEvaluation (q : FamilyParameter) : CoordinatePoint :=
  phi q.1.1 q.1.2 q.2

def translateFamily (q : FamilyParameter) (p : CoordinatePoint) : FamilyParameter :=
  ((translatePair p q.1.1,q.1.2+p.1.1),q.2)

def lineEvaluation (q : LineParameter) : CoordinatePoint :=
  linePoint q.1 q.2

def translateLineParameter (q : LineParameter) (p : CoordinatePoint) : LineParameter :=
  (translateLine p q.1,q.2+p.1.1)

def rightShear (q : CoordinatePoint) : CoordinatePoint≃L[ℝ]CoordinatePoint where
  toLinearEquiv := {
    toFun := fun p => ((p.1.1,p.1.2),p.2+p.1.1*q.1.2)
    invFun := fun p => ((p.1.1,p.1.2),p.2-p.1.1*q.1.2)
    left_inv := by intro p; ext <;> dsimp <;> ring
    right_inv := by intro p; ext <;> dsimp <;> ring
    map_add' := by intro p z; ext <;> dsimp <;> ring
    map_smul' := by intro c p; ext <;> dsimp <;> ring }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def familyDerivative (q : FamilyParameter) : FamilyParameter→L[ℝ]CoordinatePoint :=
  fderiv ℝ familyEvaluation q

def lineDerivative (q : LineParameter) : LineParameter→L[ℝ]CoordinatePoint :=
  fderiv ℝ lineEvaluation q

theorem translateLine_zero (l : LineData) : translateLine (0 : CoordinatePoint) l=l := by
  ext <;> simp [translateLine]

theorem translateFamily_zero (q : FamilyParameter) :
    translateFamily q (0 : CoordinatePoint)=q := by
  simp [translateFamily,translatePair,translateLine_zero]

theorem translateLineParameter_zero (q : LineParameter) :
    translateLineParameter q (0 : CoordinatePoint)=q := by
  simp [translateLineParameter,translateLine_zero]

theorem linePoint_covariance (p : CoordinatePoint) (l : LineData) (t : ℝ) :
    linePoint (translateLine p l) (t+p.1.1)=coordinateMul p (linePoint l t) := by
  ext <;> dsimp only [linePoint,translateLine,coordinateMul] <;> ring

theorem denominator_covariance (p : CoordinatePoint) (pair : LineData×LineData) (t : ℝ) :
    denominator (translatePair p pair,t+p.1.1)=denominator (pair,t) := by
  dsimp only [denominator,translatePair,translateLine]
  ring

theorem numerator_covariance (p : CoordinatePoint) (pair : LineData×LineData) (t : ℝ) :
    numerator (translatePair p pair,t+p.1.1)=
      numerator (pair,t)+p.1.1*denominator (pair,t) := by
  dsimp only [numerator,denominator,translatePair,translateLine]
  ring

theorem discriminant_covariance (p : CoordinatePoint) (pair : LineData×LineData) :
    discriminant (translatePair p pair).1 (translatePair p pair).2=
      discriminant pair.1 pair.2 := by
  dsimp only [discriminant,translatePair,translateLine]
  ring

theorem secondParameter_covariance (p : CoordinatePoint) (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    secondParameter (translatePair p pair,t+p.1.1)=secondParameter (pair,t)+p.1.1 := by
  unfold secondParameter
  rw [numerator_covariance,denominator_covariance,add_div,mul_div_cancel_right₀ _ hd]

theorem bridgeX_covariance (p : CoordinatePoint) (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    bridgeX (translatePair p pair) (t+p.1.1)=bridgeX pair t := by
  unfold bridgeX
  rw [secondParameter_covariance p pair t hd]
  ring

theorem bridgeY_covariance (p : CoordinatePoint) (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    bridgeY (translatePair p pair) (t+p.1.1)=bridgeY pair t := by
  unfold bridgeY
  rw [secondParameter_covariance p pair t hd]
  dsimp only [translatePair,translateLine]
  ring

theorem phi_covariance (p : CoordinatePoint) (pair : LineData×LineData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    phi (translatePair p pair) (t+p.1.1) lambda=coordinateMul p (phi pair t lambda) := by
  rw [phi_formula,phi_formula]
  simp only [bridgeX_covariance p pair t hd,bridgeY_covariance p pair t hd]
  ext <;> dsimp only [translatePair,translateLine,coordinateMul] <;> ring

theorem familyEvaluation_covariance (q : FamilyParameter) (p : CoordinatePoint)
    (hd : denominator q.1≠0) :
    familyEvaluation (translateFamily q p)=coordinateMul p (familyEvaluation q) :=
  phi_covariance p q.1.1 q.1.2 q.2 hd

theorem lineEvaluation_covariance (q : LineParameter) (p : CoordinatePoint) :
    lineEvaluation (translateLineParameter q p)=coordinateMul p (lineEvaluation q) :=
  linePoint_covariance p q.1 q.2

theorem rightShear_apply (q p : CoordinatePoint) :
    rightShear q p=((p.1.1,p.1.2),p.2+p.1.1*q.1.2) := rfl

theorem coordinateMul_right_eq (q p : CoordinatePoint) :
    coordinateMul p q=rightShear q p+q := by
  rw [rightShear_apply]
  ext <;> simp [coordinateMul] <;> ring

theorem hasStrictFDerivAt_coordinateMul_right (q p : CoordinatePoint) :
    HasStrictFDerivAt (fun z : CoordinatePoint => coordinateMul z q)
      (rightShear q).toContinuousLinearMap p := by
  have he : (fun z : CoordinatePoint => coordinateMul z q)=fun z => rightShear q z+q := by
    funext z
    exact coordinateMul_right_eq q z
  rw [he]
  exact (rightShear q).hasStrictFDerivAt.add_const q

theorem contDiff_translateFamily (q : FamilyParameter) :
    ContDiff ℝ ⊤ (translateFamily q) := by
  unfold translateFamily translatePair translateLine
  fun_prop

theorem contDiff_translateLineParameter (q : LineParameter) :
    ContDiff ℝ ⊤ (translateLineParameter q) := by
  unfold translateLineParameter translateLine
  fun_prop

theorem contDiffAt_familyEvaluation (q : FamilyParameter) (hd : denominator q.1≠0) :
    ContDiffAt ℝ ⊤ familyEvaluation q := by
  have hn : ContDiff ℝ ⊤ (fun z : FamilyParameter => numerator z.1) := by
    unfold numerator
    fun_prop
  have hden : ContDiff ℝ ⊤ (fun z : FamilyParameter => denominator z.1) := by
    unfold denominator
    fun_prop
  have hs : ContDiffAt ℝ ⊤ (fun z : FamilyParameter => secondParameter z.1) q :=
    hn.contDiffAt.div hden.contDiffAt hd
  change ContDiffAt ℝ ⊤ (fun z : FamilyParameter => phi z.1.1 z.1.2 z.2) q
  simp only [phi_formula,bridgeX,bridgeY]
  fun_prop

theorem contDiff_lineEvaluation : ContDiff ℝ ⊤ lineEvaluation := by
  unfold lineEvaluation linePoint
  fun_prop

theorem hasStrictFDerivAt_familyEvaluation (q : FamilyParameter) (hd : denominator q.1≠0) :
    HasStrictFDerivAt familyEvaluation (familyDerivative q) q :=
  (contDiffAt_familyEvaluation q hd).hasStrictFDerivAt_fderiv (by simp)

theorem hasStrictFDerivAt_lineEvaluation (q : LineParameter) :
    HasStrictFDerivAt lineEvaluation (lineDerivative q) q :=
  contDiff_lineEvaluation.hasStrictFDerivAt (by simp)

theorem range_eq_top_of_comp_equiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : V→L[ℝ]CoordinatePoint) (J : CoordinatePoint→L[ℝ]V)
    (e : CoordinatePoint≃L[ℝ]CoordinatePoint)
    (h : D.comp J=e.toContinuousLinearMap) : D.range=⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨J (e.symm y),?_⟩
  calc
    _ = (D.comp J) (e.symm y) := rfl
    _ = e (e.symm y) := congrArg (fun L : CoordinatePoint→L[ℝ]CoordinatePoint => L (e.symm y)) h
    _ = y := e.apply_symm_apply y

theorem familyDerivative_range (q : FamilyParameter) (hd : denominator q.1≠0) :
    (familyDerivative q).range=⊤ := by
  let J : CoordinatePoint→L[ℝ]FamilyParameter :=
    fderiv ℝ (translateFamily q) (0 : CoordinatePoint)
  have hj : HasStrictFDerivAt (translateFamily q) J (0 : CoordinatePoint) :=
    (contDiff_translateFamily q).hasStrictFDerivAt (by simp)
  have hf : HasStrictFDerivAt familyEvaluation (familyDerivative q)
      (translateFamily q (0 : CoordinatePoint)) := by
    simpa only [translateFamily_zero] using hasStrictFDerivAt_familyEvaluation q hd
  have hc : HasStrictFDerivAt
      (fun p : CoordinatePoint => familyEvaluation (translateFamily q p))
      ((familyDerivative q).comp J) (0 : CoordinatePoint) := by
    simpa only [Function.comp_def] using hf.comp (0 : CoordinatePoint) hj
  have he : (fun p : CoordinatePoint => familyEvaluation (translateFamily q p))=
      fun p => coordinateMul p (familyEvaluation q) := by
    funext p
    exact familyEvaluation_covariance q p hd
  rw [he] at hc
  have hh : (familyDerivative q).comp J=(rightShear (familyEvaluation q)).toContinuousLinearMap :=
    hc.hasFDerivAt.unique (hasStrictFDerivAt_coordinateMul_right (familyEvaluation q) 0).hasFDerivAt
  exact range_eq_top_of_comp_equiv (familyDerivative q) J (rightShear (familyEvaluation q)) hh

theorem lineDerivative_range (q : LineParameter) : (lineDerivative q).range=⊤ := by
  let J : CoordinatePoint→L[ℝ]LineParameter :=
    fderiv ℝ (translateLineParameter q) (0 : CoordinatePoint)
  have hj : HasStrictFDerivAt (translateLineParameter q) J (0 : CoordinatePoint) :=
    (contDiff_translateLineParameter q).hasStrictFDerivAt (by simp)
  have hf : HasStrictFDerivAt lineEvaluation (lineDerivative q)
      (translateLineParameter q (0 : CoordinatePoint)) := by
    simpa only [translateLineParameter_zero] using hasStrictFDerivAt_lineEvaluation q
  have hc : HasStrictFDerivAt
      (fun p : CoordinatePoint => lineEvaluation (translateLineParameter q p))
      ((lineDerivative q).comp J) (0 : CoordinatePoint) := by
    simpa only [Function.comp_def] using hf.comp (0 : CoordinatePoint) hj
  have he : (fun p : CoordinatePoint => lineEvaluation (translateLineParameter q p))=
      fun p => coordinateMul p (lineEvaluation q) := by
    funext p
    exact lineEvaluation_covariance q p
  rw [he] at hc
  have hh : (lineDerivative q).comp J=(rightShear (lineEvaluation q)).toContinuousLinearMap :=
    hc.hasFDerivAt.unique (hasStrictFDerivAt_coordinateMul_right (lineEvaluation q) 0).hasFDerivAt
  exact range_eq_top_of_comp_equiv (lineDerivative q) J (rightShear (lineEvaluation q)) hh

theorem familyEvaluation_strict_submersion (q : FamilyParameter) (hd : denominator q.1≠0) :
    ∃ D : FamilyParameter→L[ℝ]CoordinatePoint,
      HasStrictFDerivAt familyEvaluation D q ∧ D.range=⊤ :=
  ⟨familyDerivative q,hasStrictFDerivAt_familyEvaluation q hd,familyDerivative_range q hd⟩

theorem lineEvaluation_strict_submersion (q : LineParameter) :
    ∃ D : LineParameter→L[ℝ]CoordinatePoint,
      HasStrictFDerivAt lineEvaluation D q ∧ D.range=⊤ :=
  ⟨lineDerivative q,hasStrictFDerivAt_lineEvaluation q,lineDerivative_range q⟩

end
end RicciVerification.H3IncidenceFamilySubmersion

#print axioms RicciVerification.H3IncidenceFamilySubmersion.FamilyParameter
#print axioms RicciVerification.H3IncidenceFamilySubmersion.LineParameter
#print axioms RicciVerification.H3IncidenceFamilySubmersion.translateLine
#print axioms RicciVerification.H3IncidenceFamilySubmersion.translatePair
#print axioms RicciVerification.H3IncidenceFamilySubmersion.familyEvaluation
#print axioms RicciVerification.H3IncidenceFamilySubmersion.translateFamily
#print axioms RicciVerification.H3IncidenceFamilySubmersion.lineEvaluation
#print axioms RicciVerification.H3IncidenceFamilySubmersion.translateLineParameter
#print axioms RicciVerification.H3IncidenceFamilySubmersion.rightShear
#print axioms RicciVerification.H3IncidenceFamilySubmersion.familyDerivative
#print axioms RicciVerification.H3IncidenceFamilySubmersion.lineDerivative
#print axioms RicciVerification.H3IncidenceFamilySubmersion.translateLine_zero
#print axioms RicciVerification.H3IncidenceFamilySubmersion.translateFamily_zero
#print axioms RicciVerification.H3IncidenceFamilySubmersion.translateLineParameter_zero
#print axioms RicciVerification.H3IncidenceFamilySubmersion.linePoint_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.denominator_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.numerator_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.discriminant_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.secondParameter_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.bridgeX_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.bridgeY_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.phi_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.familyEvaluation_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.lineEvaluation_covariance
#print axioms RicciVerification.H3IncidenceFamilySubmersion.rightShear_apply
#print axioms RicciVerification.H3IncidenceFamilySubmersion.coordinateMul_right_eq
#print axioms RicciVerification.H3IncidenceFamilySubmersion.hasStrictFDerivAt_coordinateMul_right
#print axioms RicciVerification.H3IncidenceFamilySubmersion.contDiff_translateFamily
#print axioms RicciVerification.H3IncidenceFamilySubmersion.contDiff_translateLineParameter
#print axioms RicciVerification.H3IncidenceFamilySubmersion.contDiffAt_familyEvaluation
#print axioms RicciVerification.H3IncidenceFamilySubmersion.contDiff_lineEvaluation
#print axioms RicciVerification.H3IncidenceFamilySubmersion.hasStrictFDerivAt_familyEvaluation
#print axioms RicciVerification.H3IncidenceFamilySubmersion.hasStrictFDerivAt_lineEvaluation
#print axioms RicciVerification.H3IncidenceFamilySubmersion.range_eq_top_of_comp_equiv
#print axioms RicciVerification.H3IncidenceFamilySubmersion.familyDerivative_range
#print axioms RicciVerification.H3IncidenceFamilySubmersion.lineDerivative_range
#print axioms RicciVerification.H3IncidenceFamilySubmersion.familyEvaluation_strict_submersion
#print axioms RicciVerification.H3IncidenceFamilySubmersion.lineEvaluation_strict_submersion