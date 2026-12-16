module

public import RicciVerification.H3HorizontalIncidenceChart
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Actual ruled-surface geometry for the corrected CK horizontal-incidence route.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI supplied these new
bodies; it is excluded from independent review of them. The primary-authored
H3HorizontalIncidenceChart supplies the actual rational incidence chart, informed
by the separately credited lean_reuse_review derivation. Earlier nonsymmetric H3
coordinate and phase suppliers have their own recorded AI authorship.

The maps below use the actual ordered nonsymmetric multiplication. At a pair with
nonzero discriminant and a nonzero incidence denominator, the two bridge
coordinates are genuine displacements between the two horizontal lines.
The contact form is dz-x*dy. All tangent formulas are derivatives of the defined
maps, rather than assumed contact or Jacobian identities. For coordinate columns
(t,lambda,u), the determinant has a MINUS sign:
  -lambda*(1-lambda)*(bridgeY-a*bridgeX)^2.
Thus negative lambda as well as lambda in (0,1) is allowed.

This pays a ruled-surface derivative and strict-submersion supplier only.
It does not construct the intersection charts needed by SurfaceLineMassTransfer,
prove phase coverage, apply CK classification, or prove Naor--Young.
The formulas are motivated by Cheeger--Kleiner arXiv:0907.3295v2, Lemmas 5.7/5.10.
Canonical calculus and finite-dimensional algebra retain the pinned Mathlib
Apache 2.0 notices, including Sebastien Gouezel and Floris van Doorn (ContDiff),
Gabriel Ebner, Yury Kudryashov and Eric Wieser (product derivatives), and the
contributors to scalar derivatives, finite-dimensional linear maps and matrices.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
namespace RicciVerification.H3IncidenceRuledSurface
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart

def bridgeX (pair : LineData×LineData) (t : ℝ) : ℝ :=
  secondParameter (pair,t)-t

def bridgeY (pair : LineData×LineData) (t : ℝ) : ℝ :=
  pair.2.1*secondParameter (pair,t)+pair.2.2.1-(pair.1.1*t+pair.1.2.1)

def bridgeGap (pair : LineData×LineData) (t : ℝ) : ℝ :=
  bridgeY pair t-pair.1.1*bridgeX pair t

def secondSlope (pair : LineData×LineData) (t : ℝ) : ℝ :=
  -discriminant pair.1 pair.2/(denominator (pair,t))^2

def phi (pair : LineData×LineData) (t lambda : ℝ) : CoordinatePoint :=
  coordinateMul (linePoint pair.1 t)
    (coordinateExp (lambda • (forward (pair,t)).2))

def thickened (pair : LineData×LineData) (q : CoordinatePoint) : CoordinatePoint :=
  coordinateMul (phi pair q.1.1 q.1.2)
    (coordinateExp (q.2 • ((1,pair.1.1) : Horizontal)))

def surfaceT (pair : LineData×LineData) (t lambda : ℝ) : CoordinatePoint :=
  ((1+lambda*(secondSlope pair t-1),
    pair.1.1+lambda*(pair.2.1*secondSlope pair t-pair.1.1)),
   pair.1.1*t+
    (lambda^2/2)*((secondSlope pair t-1)*bridgeY pair t+
      bridgeX pair t*(pair.2.1*secondSlope pair t-pair.1.1))+
    lambda*(bridgeY pair t+t*(pair.2.1*secondSlope pair t-pair.1.1)))

def surfaceLambda (pair : LineData×LineData) (t lambda : ℝ) : CoordinatePoint :=
  ((bridgeX pair t,bridgeY pair t),(t+lambda*bridgeX pair t)*bridgeY pair t)

def firstLineTangent (pair : LineData×LineData) (t lambda : ℝ) : CoordinatePoint :=
  ((1,pair.1.1),(phi pair t lambda).1.1*pair.1.1)

def contactForm (p : CoordinatePoint) : CoordinatePoint →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ Horizontal ℝ-
    p.1.1 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ Horizontal ℝ))

def thickenedDerivative (pair : LineData×LineData) (t lambda : ℝ) :
    CoordinatePoint →L[ℝ] CoordinatePoint :=
  fderiv ℝ (thickened pair) ((t,lambda),0)

def vectorFrameMatrix (v w z : CoordinatePoint) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![v.1.1,w.1.1,z.1.1],![v.1.2,w.1.2,z.1.2],![v.2,w.2,z.2]]

def thickenedJacobianMatrix (pair : LineData×LineData) (t lambda : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  vectorFrameMatrix
    (thickenedDerivative pair t lambda ((1,0),0))
    (thickenedDerivative pair t lambda ((0,1),0))
    (thickenedDerivative pair t lambda ((0,0),1))

theorem forward_bridge (pair : LineData×LineData) (t : ℝ) :
    (forward (pair,t)).2=(bridgeX pair t,bridgeY pair t) := rfl

theorem bridge_denominator (pair : LineData×LineData) (t : ℝ) :
    bridgeY pair t-pair.2.1*bridgeX pair t=denominator (pair,t) := by
  dsimp only [bridgeX,bridgeY,denominator]
  ring

theorem discriminant_eq_denominator_gap (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    discriminant pair.1 pair.2=denominator (pair,t)*bridgeGap pair t := by
  have h := discriminant_forward (pair,t) hd
  change discriminant pair.1 pair.2=
    (bridgeY pair t-pair.2.1*bridgeX pair t)*
      (bridgeY pair t-pair.1.1*bridgeX pair t) at h
  rw [bridge_denominator] at h
  exact h

theorem bridgeGap_ne_zero (pair : LineData×LineData) (t : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0) :
    bridgeGap pair t≠0 := by
  intro h
  have he := discriminant_eq_denominator_gap pair t hd
  rw [h,mul_zero] at he
  exact hD he

theorem secondSlope_mul_denominator (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    secondSlope pair t*denominator (pair,t)= -bridgeGap pair t := by
  rw [secondSlope,discriminant_eq_denominator_gap pair t hd]
  field_simp [hd]
  <;> ring

theorem secondSlope_ratio (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    secondSlope pair t= -(bridgeY pair t-pair.1.1*bridgeX pair t)/
      (bridgeY pair t-pair.2.1*bridgeX pair t) := by
  rw [bridge_denominator]
  change secondSlope pair t= -bridgeGap pair t/denominator (pair,t)
  rw [secondSlope,discriminant_eq_denominator_gap pair t hd]
  field_simp [hd]
  <;> ring

theorem phi_formula (pair : LineData×LineData) (t lambda : ℝ) :
    phi pair t lambda=
      ((t+lambda*bridgeX pair t,pair.1.1*t+pair.1.2.1+lambda*bridgeY pair t),
       pair.1.2.2+pair.1.1*t^2/2+
         (lambda^2/2)*(bridgeX pair t*bridgeY pair t)+
         lambda*(t*bridgeY pair t)) := by
  unfold phi
  rw [forward_bridge]
  ext <;> dsimp only [coordinateMul,linePoint,coordinateExp,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] <;> ring

theorem thickened_formula (pair : LineData×LineData) (t lambda u : ℝ) :
    thickened pair ((t,lambda),u)=
      (((phi pair t lambda).1.1+u,(phi pair t lambda).1.2+u*pair.1.1),
       (phi pair t lambda).2+(u^2/2)*pair.1.1+
         (phi pair t lambda).1.1*(u*pair.1.1)) := by
  ext <;> dsimp only [thickened,coordinateMul,coordinateExp,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] <;> ring

theorem thickened_zero (pair : LineData×LineData) (t lambda : ℝ) :
    thickened pair ((t,lambda),0)=phi pair t lambda := by
  rw [thickened_formula]
  ext <;> simp

theorem phi_zero (pair : LineData×LineData) (t : ℝ) :
    phi pair t 0=linePoint pair.1 t := by
  rw [phi_formula]
  ext <;> simp [linePoint]

theorem phi_one (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    phi pair t 1=linePoint pair.2 (secondParameter (pair,t)) := by
  simpa only [phi,one_smul,forward] using endpoint_forward (pair,t) hd

theorem contactForm_apply (p w : CoordinatePoint) :
    contactForm p w=w.2-p.1.1*w.1.2 := rfl

theorem hasDerivAt_secondParameter (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    HasDerivAt (fun tau : ℝ => secondParameter (pair,tau))
      (secondSlope pair t) t := by
  have hn : HasDerivAt (fun tau : ℝ => numerator (pair,tau))
      (-(pair.2.2.1-pair.1.2.1)) t := by
    dsimp only [numerator]
    convert (hasDerivAt_const t (2*(pair.2.2.2-pair.1.2.2))).sub
      ((hasDerivAt_id t).const_mul (pair.2.2.1-pair.1.2.1)) using 1 <;>
      (try funext tau) <;>
      (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  have hden : HasDerivAt (fun tau : ℝ => denominator (pair,tau))
      (pair.2.1-pair.1.1) t := by
    dsimp only [denominator]
    convert ((hasDerivAt_id t).const_mul (pair.2.1-pair.1.1)).add
      (hasDerivAt_const t (pair.2.2.1-pair.1.2.1)) using 1 <;>
      (try funext tau) <;>
      (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  have he : ((-(pair.2.2.1-pair.1.2.1))*denominator (pair,t)-
      numerator (pair,t)*(pair.2.1-pair.1.1))/(denominator (pair,t))^2=
        secondSlope pair t := by
    dsimp only [numerator,denominator,secondSlope,discriminant]
    ring
  convert hn.div hden hd using 1 <;>
    (try funext tau) <;> simp only [secondParameter,Pi.div_apply,he] <;> ring

theorem hasDerivAt_bridgeX (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    HasDerivAt (bridgeX pair) (secondSlope pair t-1) t :=
  (hasDerivAt_secondParameter pair t hd).sub (hasDerivAt_id t)

theorem hasDerivAt_bridgeY (pair : LineData×LineData) (t : ℝ)
    (hd : denominator (pair,t)≠0) :
    HasDerivAt (bridgeY pair) (pair.2.1*secondSlope pair t-pair.1.1) t := by
  have h := (((hasDerivAt_secondParameter pair t hd).const_mul pair.2.1).add
    (hasDerivAt_const t pair.2.2.1)).sub
      (((hasDerivAt_id t).const_mul pair.1.1).add
        (hasDerivAt_const t pair.1.2.1))
  convert h using 1 <;>
    (try funext tau) <;>
    (try simp only [bridgeY,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring

theorem hasDerivAt_phi_t (pair : LineData×LineData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    HasDerivAt (fun tau : ℝ => phi pair tau lambda) (surfaceT pair t lambda) t := by
  have hX := hasDerivAt_bridgeX pair t hd
  have hY := hasDerivAt_bridgeY pair t hd
  have hx : HasDerivAt (fun tau : ℝ => tau+lambda*bridgeX pair tau)
      (surfaceT pair t lambda).1.1 t := by
    convert (hasDerivAt_id t).add (hX.const_mul lambda) using 1 <;>
      (try funext tau) <;>
      (try simp only [surfaceT,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  have hy : HasDerivAt
      (fun tau : ℝ => pair.1.1*tau+pair.1.2.1+lambda*bridgeY pair tau)
      (surfaceT pair t lambda).1.2 t := by
    convert (((hasDerivAt_id t).const_mul pair.1.1).add
      (hasDerivAt_const t pair.1.2.1)).add (hY.const_mul lambda) using 1 <;>
      (try funext tau) <;>
      (try simp only [surfaceT,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  have hz : HasDerivAt
      (fun tau : ℝ => pair.1.2.2+pair.1.1*tau^2/2+
        (lambda^2/2)*(bridgeX pair tau*bridgeY pair tau)+
          lambda*(tau*bridgeY pair tau)) (surfaceT pair t lambda).2 t := by
    convert (((hasDerivAt_const t pair.1.2.2).add
      ((((hasDerivAt_id t).pow 2).const_mul pair.1.1).div_const 2)).add
        ((hX.mul hY).const_mul (lambda^2/2))).add
          (((hasDerivAt_id t).mul hY).const_mul lambda) using 1 <;>
      (try funext tau) <;>
      (try simp only [surfaceT,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  simpa only [phi_formula] using (hx.prodMk hy).prodMk hz

theorem hasDerivAt_phi_lambda (pair : LineData×LineData) (t lambda : ℝ) :
    HasDerivAt (fun ell : ℝ => phi pair t ell) (surfaceLambda pair t lambda) lambda := by
  have hx : HasDerivAt (fun ell : ℝ => t+ell*bridgeX pair t)
      (bridgeX pair t) lambda := by
    convert (hasDerivAt_const lambda t).add
      ((hasDerivAt_id lambda).mul_const (bridgeX pair t)) using 1 <;>
      (try funext tau) <;>
      (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  have hy : HasDerivAt
      (fun ell : ℝ => pair.1.1*t+pair.1.2.1+ell*bridgeY pair t)
      (bridgeY pair t) lambda := by
    convert (hasDerivAt_const lambda (pair.1.1*t+pair.1.2.1)).add
      ((hasDerivAt_id lambda).mul_const (bridgeY pair t)) using 1 <;>
      (try funext tau) <;>
      (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  have hz : HasDerivAt
      (fun ell : ℝ => pair.1.2.2+pair.1.1*t^2/2+
        (ell^2/2)*(bridgeX pair t*bridgeY pair t)+ell*(t*bridgeY pair t))
      ((t+lambda*bridgeX pair t)*bridgeY pair t) lambda := by
    convert ((hasDerivAt_const lambda (pair.1.2.2+pair.1.1*t^2/2)).add
      ((((hasDerivAt_id lambda).pow 2).div_const 2).mul_const
        (bridgeX pair t*bridgeY pair t))).add
          ((hasDerivAt_id lambda).mul_const (t*bridgeY pair t)) using 1 <;>
      (try funext tau) <;>
      (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  simpa only [phi_formula,surfaceLambda] using (hx.prodMk hy).prodMk hz

theorem hasDerivAt_thickened_u_zero (pair : LineData×LineData) (t lambda : ℝ) :
    HasDerivAt (fun u : ℝ => thickened pair ((t,lambda),u))
      (firstLineTangent pair t lambda) 0 := by
  have hx : HasDerivAt (fun u : ℝ => (phi pair t lambda).1.1+u) 1 0 := by
    convert (hasDerivAt_const 0 (phi pair t lambda).1.1).add
      (hasDerivAt_id 0) using 1 <;>
      (try funext tau) <;>
      (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  have hy : HasDerivAt (fun u : ℝ => (phi pair t lambda).1.2+u*pair.1.1)
      pair.1.1 0 := by
    convert (hasDerivAt_const 0 (phi pair t lambda).1.2).add
      ((hasDerivAt_id 0).mul_const pair.1.1) using 1 <;>
      (try funext tau) <;>
      (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  have hz : HasDerivAt
      (fun u : ℝ => (phi pair t lambda).2+(u^2/2)*pair.1.1+
        (phi pair t lambda).1.1*(u*pair.1.1))
      ((phi pair t lambda).1.1*pair.1.1) 0 := by
    convert ((hasDerivAt_const 0 (phi pair t lambda).2).add
      ((((hasDerivAt_id 0).pow 2).div_const 2).mul_const pair.1.1)).add
        (((hasDerivAt_id 0).mul_const pair.1.1).const_mul (phi pair t lambda).1.1)
      using 1 <;>
      (try funext tau) <;>
      (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Pi.pow_apply,id_eq]) <;> ring
  simpa only [thickened_formula,firstLineTangent] using (hx.prodMk hy).prodMk hz

theorem contact_phi_lambda (pair : LineData×LineData) (t lambda : ℝ) :
    contactForm (phi pair t lambda) (surfaceLambda pair t lambda)=0 := by
  rw [contactForm_apply,phi_formula]
  dsimp only [surfaceLambda]
  ring

theorem contact_firstLineTangent (pair : LineData×LineData) (t lambda : ℝ) :
    contactForm (phi pair t lambda) (firstLineTangent pair t lambda)=0 := by
  rw [contactForm_apply]
  dsimp only [firstLineTangent]
  ring

theorem contact_phi_t (pair : LineData×LineData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    contactForm (phi pair t lambda) (surfaceT pair t lambda)=
      lambda*(1-lambda)*bridgeGap pair t := by
  rw [contactForm_apply,phi_formula]
  calc
    _ = lambda*bridgeGap pair t+(lambda^2/2)*
        (secondSlope pair t*(bridgeY pair t-pair.2.1*bridgeX pair t)-bridgeGap pair t) := by
      dsimp only [surfaceT,bridgeGap]
      ring
    _ = lambda*bridgeGap pair t+(lambda^2/2)*(-bridgeGap pair t-bridgeGap pair t) := by
      rw [bridge_denominator,secondSlope_mul_denominator pair t hd]
    _ = _ := by ring

theorem contact_phi_t_ne_zero (pair : LineData×LineData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) :
    contactForm (phi pair t lambda) (surfaceT pair t lambda)≠0 := by
  rw [contact_phi_t pair t lambda hd]
  exact mul_ne_zero (mul_ne_zero hl0 (sub_ne_zero.mpr (Ne.symm hl1)))
    (bridgeGap_ne_zero pair t hD hd)

theorem contDiffAt_thickened (pair : LineData×LineData) (q : CoordinatePoint)
    (hd : denominator (pair,q.1.1)≠0) :
    ContDiffAt ℝ ⊤ (thickened pair) q := by
  have hn : ContDiff ℝ ⊤ (fun z : CoordinatePoint => numerator (pair,z.1.1)) := by
    unfold numerator
    fun_prop
  have hden : ContDiff ℝ ⊤ (fun z : CoordinatePoint => denominator (pair,z.1.1)) := by
    unfold denominator
    fun_prop
  have hs : ContDiffAt ℝ ⊤
      (fun z : CoordinatePoint => secondParameter (pair,z.1.1)) q :=
    hn.contDiffAt.div hden.contDiffAt hd
  have hX : ContDiffAt ℝ ⊤ (fun z : CoordinatePoint => bridgeX pair z.1.1) q := by
    dsimp only [bridgeX]
    fun_prop
  have hY : ContDiffAt ℝ ⊤ (fun z : CoordinatePoint => bridgeY pair z.1.1) q := by
    dsimp only [bridgeY]
    fun_prop
  have hP : ContDiffAt ℝ ⊤ (fun z : CoordinatePoint => phi pair z.1.1 z.1.2) q := by
    simp only [phi_formula]
    fun_prop
  change ContDiffAt ℝ ⊤
    (fun z : CoordinatePoint => thickened pair ((z.1.1,z.1.2),z.2)) q
  simp only [thickened_formula]
  fun_prop

theorem hasStrictFDerivAt_thickened (pair : LineData×LineData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    HasStrictFDerivAt (thickened pair) (thickenedDerivative pair t lambda) ((t,lambda),0) := by
  exact (contDiffAt_thickened pair ((t,lambda),0) hd).hasStrictFDerivAt_fderiv (by simp)

theorem thickenedDerivative_columns (pair : LineData×LineData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    thickenedDerivative pair t lambda ((1,0),0)=surfaceT pair t lambda ∧
    thickenedDerivative pair t lambda ((0,1),0)=surfaceLambda pair t lambda ∧
    thickenedDerivative pair t lambda ((0,0),1)=firstLineTangent pair t lambda := by
  have hf := (hasStrictFDerivAt_thickened pair t lambda hd).hasFDerivAt
  have ht : HasDerivAt (fun tau : ℝ => ((tau,lambda),0) : ℝ → CoordinatePoint)
      ((1,0),0) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t lambda)).prodMk (hasDerivAt_const t 0)
  have hl : HasDerivAt (fun ell : ℝ => ((t,ell),0) : ℝ → CoordinatePoint)
      ((0,1),0) lambda :=
    ((hasDerivAt_const lambda t).prodMk (hasDerivAt_id lambda)).prodMk
      (hasDerivAt_const lambda 0)
  have hu : HasDerivAt (fun u : ℝ => ((t,lambda),u) : ℝ → CoordinatePoint)
      ((0,0),1) 0 :=
    ((hasDerivAt_const 0 t).prodMk (hasDerivAt_const 0 lambda)).prodMk (hasDerivAt_id 0)
  have htc : HasDerivAt (fun tau : ℝ => thickened pair ((tau,lambda),0))
      (thickenedDerivative pair t lambda ((1,0),0)) t := by
    simpa only [Function.comp_def] using hf.comp_hasDerivAt t ht
  have hlc : HasDerivAt (fun ell : ℝ => thickened pair ((t,ell),0))
      (thickenedDerivative pair t lambda ((0,1),0)) lambda := by
    simpa only [Function.comp_def] using hf.comp_hasDerivAt lambda hl
  have huc : HasDerivAt (fun u : ℝ => thickened pair ((t,lambda),u))
      (thickenedDerivative pair t lambda ((0,0),1)) 0 := by
    simpa only [Function.comp_def] using hf.comp_hasDerivAt 0 hu
  refine ⟨htc.unique ?_,hlc.unique ?_,huc.unique (hasDerivAt_thickened_u_zero pair t lambda)⟩
  · simpa only [thickened_zero] using hasDerivAt_phi_t pair t lambda hd
  · simpa only [thickened_zero] using hasDerivAt_phi_lambda pair t lambda

theorem thickenedDerivative_apply (pair : LineData×LineData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) (w : CoordinatePoint) :
    thickenedDerivative pair t lambda w=
      w.1.1 • surfaceT pair t lambda+w.1.2 • surfaceLambda pair t lambda+
        w.2 • firstLineTangent pair t lambda := by
  obtain ⟨h0,h1,h2⟩ := thickenedDerivative_columns pair t lambda hd
  have he : w=w.1.1 • (((1,0),0) : CoordinatePoint)+
      w.1.2 • (((0,1),0) : CoordinatePoint)+w.2 • (((0,0),1) : CoordinatePoint) := by
    ext <;> simp
  calc
    _ = thickenedDerivative pair t lambda
        (w.1.1 • (((1,0),0) : CoordinatePoint)+
          w.1.2 • (((0,1),0) : CoordinatePoint)+
            w.2 • (((0,0),1) : CoordinatePoint)) := congrArg _ he
    _ = _ := by rw [map_add,map_add,map_smul,map_smul,map_smul,h0,h1,h2]

theorem thickenedDerivative_injective (pair : LineData×LineData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) :
    Function.Injective (thickenedDerivative pair t lambda) := by
  have htheta := contact_phi_t_ne_zero pair t lambda hD hd hl0 hl1
  have hgap := bridgeGap_ne_zero pair t hD hd
  have hker : ∀w : CoordinatePoint, thickenedDerivative pair t lambda w=0 → w=0 := by
    intro w hw
    have hc := congrArg (contactForm (phi pair t lambda)) hw
    rw [thickenedDerivative_apply pair t lambda hd] at hc
    simp only [map_add,map_smul,smul_eq_mul,contact_phi_lambda,
      contact_firstLineTangent,mul_zero,add_zero,map_zero] at hc
    have ht : w.1.1=0 := (mul_eq_zero.mp hc).resolve_right htheta
    rw [thickenedDerivative_apply pair t lambda hd,ht] at hw
    simp only [zero_smul,zero_add] at hw
    have hx := congrArg (fun z : CoordinatePoint => z.1.1) hw
    have hy := congrArg (fun z : CoordinatePoint => z.1.2) hw
    change w.1.2*bridgeX pair t+w.2*1=0 at hx
    change w.1.2*bridgeY pair t+w.2*pair.1.1=0 at hy
    have hb : w.1.2*bridgeGap pair t=0 := by
      calc
        _ = (w.1.2*bridgeY pair t+w.2*pair.1.1)-
          pair.1.1*(w.1.2*bridgeX pair t+w.2*1) := by
            dsimp only [bridgeGap]
            ring
        _ = 0 := by rw [hy,hx]; ring
    have hl : w.1.2=0 := (mul_eq_zero.mp hb).resolve_right hgap
    have hu : w.2=0 := by simpa only [hl,zero_mul,zero_add,mul_one] using hx
    exact Prod.ext (Prod.ext ht hl) hu
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,hxy,sub_self]

theorem thickenedDerivative_range (pair : LineData×LineData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) :
    (thickenedDerivative pair t lambda).range=⊤ := by
  exact LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective
      (f:=(thickenedDerivative pair t lambda).toLinearMap)).mp
        (thickenedDerivative_injective pair t lambda hD hd hl0 hl1))

theorem surface_tangent_injective (pair : LineData×LineData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) :
    Function.Injective (fun w : Horizontal =>
      w.1 • surfaceT pair t lambda+w.2 • surfaceLambda pair t lambda) := by
  intro v w h
  have he : thickenedDerivative pair t lambda (v,0)=
      thickenedDerivative pair t lambda (w,0) := by
    simpa only [thickenedDerivative_apply pair t lambda hd,zero_smul,add_zero] using h
  exact congrArg Prod.fst
    (thickenedDerivative_injective pair t lambda hD hd hl0 hl1 he)

theorem vectorFrameMatrix_det_contact (p z : CoordinatePoint) (X Y a : ℝ) :
    (vectorFrameMatrix z ((X,Y),p.1.1*Y) ((1,a),p.1.1*a)).det=
      (z.2-p.1.1*z.1.2)*(a*X-Y) := by
  simp [vectorFrameMatrix,Matrix.det_fin_three] <;> ring

theorem ruled_frame_det (pair : LineData×LineData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    (vectorFrameMatrix (surfaceT pair t lambda) (surfaceLambda pair t lambda)
      (firstLineTangent pair t lambda)).det=
        -lambda*(1-lambda)*(bridgeGap pair t)^2 := by
  have hv : surfaceLambda pair t lambda=
      ((bridgeX pair t,bridgeY pair t),(phi pair t lambda).1.1*bridgeY pair t) := by
    rw [phi_formula]
    rfl
  rw [hv]
  change (vectorFrameMatrix (surfaceT pair t lambda)
    ((bridgeX pair t,bridgeY pair t),(phi pair t lambda).1.1*bridgeY pair t)
    ((1,pair.1.1),(phi pair t lambda).1.1*pair.1.1)).det=_
  rw [vectorFrameMatrix_det_contact]
  have hg : pair.1.1*bridgeX pair t-bridgeY pair t= -bridgeGap pair t := by
    dsimp only [bridgeGap]
    ring
  rw [hg]
  change contactForm (phi pair t lambda) (surfaceT pair t lambda)*
    (-bridgeGap pair t)=_
  rw [contact_phi_t pair t lambda hd]
  ring

theorem thickenedJacobianMatrix_det (pair : LineData×LineData) (t lambda : ℝ)
    (hd : denominator (pair,t)≠0) :
    (thickenedJacobianMatrix pair t lambda).det=
      -lambda*(1-lambda)*(bridgeGap pair t)^2 := by
  obtain ⟨h0,h1,h2⟩ := thickenedDerivative_columns pair t lambda hd
  unfold thickenedJacobianMatrix
  rw [h0,h1,h2]
  exact ruled_frame_det pair t lambda hd

theorem thickenedJacobianMatrix_det_ne_zero (pair : LineData×LineData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) :
    (thickenedJacobianMatrix pair t lambda).det≠0 := by
  rw [thickenedJacobianMatrix_det pair t lambda hd]
  exact mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr hl0) (sub_ne_zero.mpr (Ne.symm hl1)))
    (pow_ne_zero 2 (bridgeGap_ne_zero pair t hD hd))

theorem thickened_strict_submersion (pair : LineData×LineData) (t lambda : ℝ)
    (hD : discriminant pair.1 pair.2≠0) (hd : denominator (pair,t)≠0)
    (hl0 : lambda≠0) (hl1 : lambda≠1) :
    ∃ f' : CoordinatePoint →L[ℝ] CoordinatePoint,
      HasStrictFDerivAt (thickened pair) f' ((t,lambda),0) ∧ f'.range=⊤ :=
  ⟨thickenedDerivative pair t lambda,hasStrictFDerivAt_thickened pair t lambda hd,
    thickenedDerivative_range pair t lambda hD hd hl0 hl1⟩

end
end RicciVerification.H3IncidenceRuledSurface

#print axioms RicciVerification.H3IncidenceRuledSurface.bridgeX
#print axioms RicciVerification.H3IncidenceRuledSurface.bridgeY
#print axioms RicciVerification.H3IncidenceRuledSurface.bridgeGap
#print axioms RicciVerification.H3IncidenceRuledSurface.secondSlope
#print axioms RicciVerification.H3IncidenceRuledSurface.phi
#print axioms RicciVerification.H3IncidenceRuledSurface.thickened
#print axioms RicciVerification.H3IncidenceRuledSurface.surfaceT
#print axioms RicciVerification.H3IncidenceRuledSurface.surfaceLambda
#print axioms RicciVerification.H3IncidenceRuledSurface.firstLineTangent
#print axioms RicciVerification.H3IncidenceRuledSurface.contactForm
#print axioms RicciVerification.H3IncidenceRuledSurface.thickenedDerivative
#print axioms RicciVerification.H3IncidenceRuledSurface.vectorFrameMatrix
#print axioms RicciVerification.H3IncidenceRuledSurface.thickenedJacobianMatrix
#print axioms RicciVerification.H3IncidenceRuledSurface.forward_bridge
#print axioms RicciVerification.H3IncidenceRuledSurface.bridge_denominator
#print axioms RicciVerification.H3IncidenceRuledSurface.discriminant_eq_denominator_gap
#print axioms RicciVerification.H3IncidenceRuledSurface.bridgeGap_ne_zero
#print axioms RicciVerification.H3IncidenceRuledSurface.secondSlope_mul_denominator
#print axioms RicciVerification.H3IncidenceRuledSurface.secondSlope_ratio
#print axioms RicciVerification.H3IncidenceRuledSurface.phi_formula
#print axioms RicciVerification.H3IncidenceRuledSurface.thickened_formula
#print axioms RicciVerification.H3IncidenceRuledSurface.thickened_zero
#print axioms RicciVerification.H3IncidenceRuledSurface.phi_zero
#print axioms RicciVerification.H3IncidenceRuledSurface.phi_one
#print axioms RicciVerification.H3IncidenceRuledSurface.contactForm_apply
#print axioms RicciVerification.H3IncidenceRuledSurface.hasDerivAt_secondParameter
#print axioms RicciVerification.H3IncidenceRuledSurface.hasDerivAt_bridgeX
#print axioms RicciVerification.H3IncidenceRuledSurface.hasDerivAt_bridgeY
#print axioms RicciVerification.H3IncidenceRuledSurface.hasDerivAt_phi_t
#print axioms RicciVerification.H3IncidenceRuledSurface.hasDerivAt_phi_lambda
#print axioms RicciVerification.H3IncidenceRuledSurface.hasDerivAt_thickened_u_zero
#print axioms RicciVerification.H3IncidenceRuledSurface.contact_phi_lambda
#print axioms RicciVerification.H3IncidenceRuledSurface.contact_firstLineTangent
#print axioms RicciVerification.H3IncidenceRuledSurface.contact_phi_t
#print axioms RicciVerification.H3IncidenceRuledSurface.contact_phi_t_ne_zero
#print axioms RicciVerification.H3IncidenceRuledSurface.contDiffAt_thickened
#print axioms RicciVerification.H3IncidenceRuledSurface.hasStrictFDerivAt_thickened
#print axioms RicciVerification.H3IncidenceRuledSurface.thickenedDerivative_columns
#print axioms RicciVerification.H3IncidenceRuledSurface.thickenedDerivative_apply
#print axioms RicciVerification.H3IncidenceRuledSurface.thickenedDerivative_injective
#print axioms RicciVerification.H3IncidenceRuledSurface.thickenedDerivative_range
#print axioms RicciVerification.H3IncidenceRuledSurface.surface_tangent_injective
#print axioms RicciVerification.H3IncidenceRuledSurface.vectorFrameMatrix_det_contact
#print axioms RicciVerification.H3IncidenceRuledSurface.ruled_frame_det
#print axioms RicciVerification.H3IncidenceRuledSurface.thickenedJacobianMatrix_det
#print axioms RicciVerification.H3IncidenceRuledSurface.thickenedJacobianMatrix_det_ne_zero
#print axioms RicciVerification.H3IncidenceRuledSurface.thickened_strict_submersion