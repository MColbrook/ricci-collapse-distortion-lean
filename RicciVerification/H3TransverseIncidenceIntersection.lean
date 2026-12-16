module

public import RicciVerification.H3IncidenceFamilySubmersion
public import RicciVerification.TransverseFamiliesIntersection
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual intersection coordinates for the H3 incidence surface and line families.

Author: Codex AI agent lean_reuse_review, exclusively authorized to author this
NEW unexecuted module. The author previously contributed to the corrected CK
incidence-chart derivation, the generic transverse-family construction and
read-only upstream reviews. The author is excluded from independent body review
of this module and of the generic constructor that the author supplied.
No Lean, native command, SSH, native log, kernel or Comparator was executed by
the author for this draft. Subsequent primary elaboration fixes and checks must
be recorded separately.

The actual ruled family is put in PARAMETER-FIRST order:
  (pair,(t,lambda)) |-> phi pair t lambda.
The line family is the actual linePoint evaluation. Their total ranks are
derived from H3IncidenceFamilySubmersion, with an explicit continuous linear
reassociation of the surface parameters.

At q = phi pair t lambda, choose the horizontal line of slope pair.1.1 through q.
The fixed-pair surface derivative and this actual line derivative are the first
two columns and the third column of the actual thickened derivative. Thus the
difference operator required by the implicit theorem is the thickened
derivative composed with (u,v) |-> (u,-v). Its continuous linear inverse is
constructed from the proved injectivity and range of that derivative; no
Jacobian, transverse equivalence or neighborhood submersion is an input.

The generic theorem then supplies ONE common open parameter product, globally
measurable intersection coordinates, the actual incidence identity, prescribed
surface/line coordinate windows, and both strict slice submersions. These are
the geometric identity/membership/submersion fields used by
SurfaceLineMassTransfer. Positivity of a surface-parameter family, phase-full
surface errors and the resulting positive line mass are separate analytic
steps. No ambient phase coverage, ordinary convexity, CK classification or
Naor--Young conclusion is asserted.

Geometric motivation: Cheeger--Kleiner, arXiv:0907.3295v2, Lemmas 5.7 and 5.10.
The separately credited Root/Math ruled-surface and total-family proofs are
reused under their actual interfaces. The canonical implicit-function API
retains Winston Yin's 2025 Apache 2.0 notice and Yury Kudryashov's 2020 inverse
function development. Canonical product derivatives, continuous linear
equivalences and the Banach inverse construction retain their pinned Mathlib
Apache 2.0 notices, including Michael Rothgang (2025 product equivalences),
Jeremy Avigad, Sebastien Gouezel, Yury Kudryashov and Eric Wieser (2019 product
derivatives), and Sebastien Gouezel (2019 Banach inverse construction).
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

namespace RicciVerification.H3TransverseIncidenceIntersection
noncomputable section
open Set H3TwoLeg H3HorizontalIncidenceChart H3IncidenceRuledSurface
  H3IncidenceFamilySubmersion

abbrev PairData := LineData×LineData

def surfaceEvaluation (z : PairData×Horizontal) : CoordinatePoint :=
  phi z.1 z.2.1 z.2.2

def familyReindex : (PairData×Horizontal) ≃L[ℝ] FamilyParameter :=
  (ContinuousLinearEquiv.prodAssoc ℝ PairData ℝ ℝ).symm

theorem familyReindex_apply (pair : PairData) (u : Horizontal) :
    familyReindex (pair,u)=((pair,u.1),u.2) := rfl

theorem surfaceEvaluation_reindex (z : PairData×Horizontal) :
    surfaceEvaluation z=familyEvaluation (familyReindex z) := rfl

theorem contDiffAt_surfaceEvaluation (pair : PairData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    ContDiffAt ℝ 1 surfaceEvaluation (pair,(t,lambda)) := by
  have hf := contDiffAt_familyEvaluation (((pair,t),lambda) : FamilyParameter) hd
  have hr : ContDiffAt ℝ ⊤
      (fun z : PairData×Horizontal => familyReindex z) (pair,(t,lambda)) :=
    familyReindex.contDiff.contDiffAt
  have h : ContDiffAt ℝ ⊤ surfaceEvaluation (pair,(t,lambda)) := by
    change ContDiffAt ℝ ⊤ (familyEvaluation ∘ familyReindex) (pair,(t,lambda))
    exact hf.comp (pair,(t,lambda)) hr
  exact h.of_le (by simp)

theorem hasStrictFDerivAt_surfaceEvaluation (pair : PairData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    HasStrictFDerivAt surfaceEvaluation
      ((familyDerivative ((pair,t),lambda)).comp familyReindex.toContinuousLinearMap)
      (pair,(t,lambda)) := by
  change HasStrictFDerivAt (familyEvaluation ∘ familyReindex)
    ((familyDerivative ((pair,t),lambda)).comp familyReindex.toContinuousLinearMap)
    (pair,(t,lambda))
  exact (hasStrictFDerivAt_familyEvaluation ((pair,t),lambda) hd).comp
    (pair,(t,lambda)) familyReindex.hasStrictFDerivAt

theorem surfaceEvaluation_fderiv (pair : PairData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    fderiv ℝ surfaceEvaluation (pair,(t,lambda))=
      (familyDerivative ((pair,t),lambda)).comp familyReindex.toContinuousLinearMap :=
  (hasStrictFDerivAt_surfaceEvaluation pair t lambda hd).hasFDerivAt.fderiv

theorem surfaceEvaluation_derivative_surjective (pair : PairData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    Function.Surjective (fderiv ℝ surfaceEvaluation (pair,(t,lambda))) := by
  rw [surfaceEvaluation_fderiv pair t lambda hd]
  intro x
  obtain ⟨z,hz⟩ := (LinearMap.range_eq_top.mp
    (familyDerivative_range (((pair,t),lambda) : FamilyParameter) hd)) x
  refine ⟨familyReindex.symm z,?_⟩
  change familyDerivative ((pair,t),lambda)
    (familyReindex (familyReindex.symm z))=x
  rw [familyReindex.apply_symm_apply]
  exact hz

def transverseTime (pair : PairData) (t lambda : ℝ) : ℝ :=
  (phi pair t lambda).1.1

def transverseLine (pair : PairData) (t lambda : ℝ) : LineData :=
  (pair.1.1,((phi pair t lambda).1.2-pair.1.1*(phi pair t lambda).1.1,
    (phi pair t lambda).2-pair.1.1*(phi pair t lambda).1.1^2/2))

/-- The entire chosen line, not only its tangent, is the actual right-flow
through the surface point. -/
theorem transverseLine_parameter_formula (pair : PairData) (t lambda n : ℝ) :
    linePoint (transverseLine pair t lambda) n=
      thickened pair ((t,lambda),n-transverseTime pair t lambda) := by
  rw [thickened_formula]
  ext <;> dsimp only [linePoint,transverseLine,transverseTime] <;> ring

theorem transverseLine_point (pair : PairData) (t lambda : ℝ) :
    linePoint (transverseLine pair t lambda) (transverseTime pair t lambda)=
      phi pair t lambda := by
  rw [transverseLine_parameter_formula,sub_self,thickened_zero]

/-- Fixing the line pair gives the first two directions of the actual
thickened derivative. This is proved by the chain rule and uniqueness. -/
theorem surfaceEvaluation_partial_derivative (pair : PairData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    (fderiv ℝ surfaceEvaluation (pair,(t,lambda))).comp
        (ContinuousLinearMap.inr ℝ PairData Horizontal)=
      (thickenedDerivative pair t lambda).comp
        (ContinuousLinearMap.inl ℝ Horizontal ℝ) := by
  have hf : HasFDerivAt surfaceEvaluation
      (fderiv ℝ surfaceEvaluation (pair,(t,lambda))) (pair,(t,lambda)) :=
    ((contDiffAt_surfaceEvaluation pair t lambda hd).hasStrictFDerivAt_fderiv
      (by simp)).hasFDerivAt
  have hs := hf.comp (t,lambda) (hasFDerivAt_prodMk_right pair (t,lambda))
  have ht := (hasStrictFDerivAt_thickened pair t lambda hd).hasFDerivAt.comp
    (t,lambda) (ContinuousLinearMap.inl ℝ Horizontal ℝ).hasFDerivAt
  change HasFDerivAt (fun u : Horizontal => thickened pair (u,0))
    ((thickenedDerivative pair t lambda).comp
      (ContinuousLinearMap.inl ℝ Horizontal ℝ)) (t,lambda) at ht
  have he : (fun u : Horizontal => thickened pair (u,0))=
      fun u : Horizontal => surfaceEvaluation (pair,u) :=
    funext (fun u => thickened_zero pair u.1 u.2)
  rw [he] at ht
  exact hs.unique ht

theorem surfaceEvaluation_partial_columns (pair : PairData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    fderiv ℝ surfaceEvaluation (pair,(t,lambda)) (0,(1,0))=
        surfaceT pair t lambda ∧
      fderiv ℝ surfaceEvaluation (pair,(t,lambda)) (0,(0,1))=
        surfaceLambda pair t lambda := by
  have h := surfaceEvaluation_partial_derivative pair t lambda hd
  have h0 := congrArg (fun L : Horizontal→L[ℝ]CoordinatePoint => L (1,0)) h
  have h1 := congrArg (fun L : Horizontal→L[ℝ]CoordinatePoint => L (0,1)) h
  change fderiv ℝ surfaceEvaluation (pair,(t,lambda)) (0,(1,0))=
    thickenedDerivative pair t lambda ((1,0),0) at h0
  change fderiv ℝ surfaceEvaluation (pair,(t,lambda)) (0,(0,1))=
    thickenedDerivative pair t lambda ((0,1),0) at h1
  exact ⟨h0.trans (thickenedDerivative_columns pair t lambda hd).1,
    h1.trans (thickenedDerivative_columns pair t lambda hd).2.1⟩

/-- The fixed chosen line has the third thickened direction, with positive
line-time orientation. The minus sign belongs to the later difference operator. -/
theorem lineEvaluation_partial_derivative (pair : PairData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    (fderiv ℝ lineEvaluation
        (transverseLine pair t lambda,transverseTime pair t lambda)).comp
        (ContinuousLinearMap.inr ℝ LineData ℝ)=
      (thickenedDerivative pair t lambda).comp
        (ContinuousLinearMap.inr ℝ Horizontal ℝ) := by
  let n0 := transverseTime pair t lambda
  let l0 := transverseLine pair t lambda
  have hf := (hasStrictFDerivAt_lineEvaluation (l0,n0)).hasFDerivAt
  have hl := hf.comp n0 (hasFDerivAt_prodMk_right l0 n0)
  have hi : HasFDerivAt (fun n : ℝ => ((t,lambda),n-n0))
      (ContinuousLinearMap.inr ℝ Horizontal ℝ) n0 :=
    (hasFDerivAt_const (t,lambda) n0).prodMk ((hasFDerivAt_id n0).sub_const n0)
  have hth : HasFDerivAt (thickened pair) (thickenedDerivative pair t lambda)
      ((t,lambda),n0-n0) := by
    simpa only [sub_self] using
      (hasStrictFDerivAt_thickened pair t lambda hd).hasFDerivAt
  have ht := hth.comp n0 hi
  change HasFDerivAt (fun n : ℝ => thickened pair ((t,lambda),n-n0))
    ((thickenedDerivative pair t lambda).comp
      (ContinuousLinearMap.inr ℝ Horizontal ℝ)) n0 at ht
  have he : (fun n : ℝ => thickened pair ((t,lambda),n-n0))=
      fun n : ℝ => lineEvaluation (l0,n) := by
    funext n
    exact (transverseLine_parameter_formula pair t lambda n).symm
  rw [he] at ht
  exact hl.unique ht

theorem lineEvaluation_partial_column (pair : PairData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    fderiv ℝ lineEvaluation
        (transverseLine pair t lambda,transverseTime pair t lambda) (0,1)=
      firstLineTangent pair t lambda := by
  have h := congrArg (fun L : ℝ→L[ℝ]CoordinatePoint => L 1)
    (lineEvaluation_partial_derivative pair t lambda hd)
  change fderiv ℝ lineEvaluation
    (transverseLine pair t lambda,transverseTime pair t lambda) (0,1)=
      thickenedDerivative pair t lambda ((0,0),1) at h
  exact h.trans (thickenedDerivative_columns pair t lambda hd).2.2

def transverseParameterSign : CoordinatePoint ≃L[ℝ] CoordinatePoint :=
  (ContinuousLinearEquiv.refl ℝ Horizontal).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)

theorem transverseParameterSign_apply (w : CoordinatePoint) :
    transverseParameterSign w=(w.1,-w.2) := rfl

def intersectionDerivativeEquiv (pair : PairData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) :
    (Horizontal×ℝ) ≃L[ℝ] CoordinatePoint :=
  transverseParameterSign.trans
    (ContinuousLinearEquiv.ofBijective (thickenedDerivative pair t lambda)
      (LinearMap.ker_eq_bot.mpr
        (thickenedDerivative_injective pair t lambda hD hd hl0 hl1))
      (thickenedDerivative_range pair t lambda hD hd hl0 hl1))

theorem intersectionDerivativeEquiv_apply (pair : PairData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) (w : Horizontal×ℝ) :
    intersectionDerivativeEquiv pair t lambda hD hd hl0 hl1 w=
      thickenedDerivative pair t lambda (w.1,-w.2) := rfl

theorem intersectionDerivativeEquiv_difference (pair : PairData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) (u : Horizontal) (v : ℝ) :
    intersectionDerivativeEquiv pair t lambda hD hd hl0 hl1 (u,v)=
      fderiv ℝ surfaceEvaluation (pair,(t,lambda)) (0,u)-
        fderiv ℝ lineEvaluation
          (transverseLine pair t lambda,transverseTime pair t lambda) (0,v) := by
  have hs := congrArg (fun L : Horizontal→L[ℝ]CoordinatePoint => L u)
    (surfaceEvaluation_partial_derivative pair t lambda hd)
  have hl := congrArg (fun L : ℝ→L[ℝ]CoordinatePoint => L v)
    (lineEvaluation_partial_derivative pair t lambda hd)
  change fderiv ℝ surfaceEvaluation (pair,(t,lambda)) (0,u)=
    thickenedDerivative pair t lambda (u,0) at hs
  change fderiv ℝ lineEvaluation
    (transverseLine pair t lambda,transverseTime pair t lambda) (0,v)=
      thickenedDerivative pair t lambda (0,v) at hl
  rw [intersectionDerivativeEquiv_apply,hs,hl,←map_sub]
  congr 1
  ext <;> simp

/-- Actual CK incidence intersection geometry on prescribed coordinate windows.

All ranks and the transverse equivalence are derived from the actual formulas.
The two strict-slice fields have the parameter order required by
SurfaceLineMassTransfer; phase and positivity hypotheses are not hidden here. -/
theorem exists_actual_intersection_coordinates
    (pair : PairData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1)
    (VM : Set Horizontal) (VN : Set ℝ) (hVM : IsOpen VM) (hVN : IsOpen VN)
    (hm0 : (t,lambda)∈VM) (hn0 : transverseTime pair t lambda∈VN) :
    ∃ (UA : Set PairData) (UB : Set LineData) (UM : Set Horizontal) (UN : Set ℝ)
      (ψ : PairData×LineData → Horizontal) (τ : PairData×LineData → ℝ),
      IsOpen UA ∧ IsOpen UB ∧ IsOpen UM ∧ IsOpen UN ∧
        pair∈UA ∧ transverseLine pair t lambda∈UB ∧
        (t,lambda)∈UM ∧ transverseTime pair t lambda∈UN ∧
        UM⊆VM ∧ UN⊆VN ∧ Measurable ψ ∧ Measurable τ ∧
        ψ (pair,transverseLine pair t lambda)=(t,lambda) ∧
        τ (pair,transverseLine pair t lambda)=transverseTime pair t lambda ∧
        (∀q∈UA×ˢUB,ContDiffAt ℝ 1 ψ q ∧ ContDiffAt ℝ 1 τ q) ∧
        (∀a∈UA,∀b∈UB,phi a (ψ (a,b)).1 (ψ (a,b)).2=
          linePoint b (τ (a,b))) ∧
        (∀a∈UA,∀b∈UB,ψ (a,b)∈UM) ∧
        (∀a∈UA,∀b∈UB,τ (a,b)∈UN) ∧
        (∀a∈UA,∀b∈UB,∃D : LineData→L[ℝ]Horizontal,
          HasStrictFDerivAt (fun y => ψ (a,y)) D b ∧ D.range=⊤) ∧
        (∀b∈UB,∀a∈UA,∃D : PairData→L[ℝ]ℝ,
          HasStrictFDerivAt (fun x => τ (x,b)) D a ∧ D.range=⊤) ∧
        (∀a∈UA,∀b∈UB,∀m∈UM,∀n∈UN,
          phi a m.1 m.2=linePoint b n ↔ (m,n)=(ψ (a,b),τ (a,b))) := by
  have heq : surfaceEvaluation (pair,(t,lambda))=
      lineEvaluation (transverseLine pair t lambda,transverseTime pair t lambda) :=
    (transverseLine_point pair t lambda).symm
  have hγ : ContDiffAt ℝ 1 lineEvaluation
      (transverseLine pair t lambda,transverseTime pair t lambda) :=
    contDiff_lineEvaluation.contDiffAt.of_le (by simp)
  have hγsurj : Function.Surjective (fderiv ℝ lineEvaluation
      (transverseLine pair t lambda,transverseTime pair t lambda)) := by
    exact LinearMap.range_eq_top.mp
      (lineDerivative_range (transverseLine pair t lambda,transverseTime pair t lambda))
  simpa only [surfaceEvaluation,lineEvaluation] using
    TransverseFamiliesIntersection.exists_transverse_intersection_coordinates
      surfaceEvaluation lineEvaluation
      pair (transverseLine pair t lambda) (t,lambda) (transverseTime pair t lambda)
      heq (contDiffAt_surfaceEvaluation pair t lambda hd) hγ
      (surfaceEvaluation_derivative_surjective pair t lambda hd) hγsurj
      (intersectionDerivativeEquiv pair t lambda hD hd hl0 hl1)
      (intersectionDerivativeEquiv_difference pair t lambda hD hd hl0 hl1)
      VM VN hVM hVN hm0 hn0

end
end RicciVerification.H3TransverseIncidenceIntersection
end

#print axioms RicciVerification.H3TransverseIncidenceIntersection.PairData
#print axioms RicciVerification.H3TransverseIncidenceIntersection.surfaceEvaluation
#print axioms RicciVerification.H3TransverseIncidenceIntersection.familyReindex
#print axioms RicciVerification.H3TransverseIncidenceIntersection.familyReindex_apply
#print axioms RicciVerification.H3TransverseIncidenceIntersection.surfaceEvaluation_reindex
#print axioms RicciVerification.H3TransverseIncidenceIntersection.contDiffAt_surfaceEvaluation
#print axioms RicciVerification.H3TransverseIncidenceIntersection.hasStrictFDerivAt_surfaceEvaluation
#print axioms RicciVerification.H3TransverseIncidenceIntersection.surfaceEvaluation_fderiv
#print axioms RicciVerification.H3TransverseIncidenceIntersection.surfaceEvaluation_derivative_surjective
#print axioms RicciVerification.H3TransverseIncidenceIntersection.transverseTime
#print axioms RicciVerification.H3TransverseIncidenceIntersection.transverseLine
#print axioms RicciVerification.H3TransverseIncidenceIntersection.transverseLine_parameter_formula
#print axioms RicciVerification.H3TransverseIncidenceIntersection.transverseLine_point
#print axioms RicciVerification.H3TransverseIncidenceIntersection.surfaceEvaluation_partial_derivative
#print axioms RicciVerification.H3TransverseIncidenceIntersection.surfaceEvaluation_partial_columns
#print axioms RicciVerification.H3TransverseIncidenceIntersection.lineEvaluation_partial_derivative
#print axioms RicciVerification.H3TransverseIncidenceIntersection.lineEvaluation_partial_column
#print axioms RicciVerification.H3TransverseIncidenceIntersection.transverseParameterSign
#print axioms RicciVerification.H3TransverseIncidenceIntersection.transverseParameterSign_apply
#print axioms RicciVerification.H3TransverseIncidenceIntersection.intersectionDerivativeEquiv
#print axioms RicciVerification.H3TransverseIncidenceIntersection.intersectionDerivativeEquiv_apply
#print axioms RicciVerification.H3TransverseIncidenceIntersection.intersectionDerivativeEquiv_difference
#print axioms RicciVerification.H3TransverseIncidenceIntersection.exists_actual_intersection_coordinates

