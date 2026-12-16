module

public import RicciVerification.H3TwoLegTopology
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! An actual horizontal incidence chart for the corrected CK Lemma 5.10 route.

Primary Codex AI authored these bodies, informed by the read-only
lean_reuse_review AI derivation of the rational incidence formula. Neither
is an independent reviewer of these bodies. The line parameterization is
in the existing nonsymmetric H3 law: (t,a*t+b,c+a*t^2/2). The bridge is the
actual horizontal group displacement, with its quadratic central term.
The maps have seven real coordinates. Division is restricted to its actual
open nonzero-denominator patch; no generic incidence or phase coverage is
assumed. This module proves the algebra and smooth patch homeomorphism,
not null transfer, the analytic CK lemma, classification or a NY bound.

Canonical product/homeomorphism/calculus and ring-normalization interfaces
are reused from the pinned Lean/Mathlib imports under their original
Apache 2.0 notices, including the contributors credited by the imported
H3TwoLegTopology module. The CK source is Cheeger and Kleiner,
arXiv:0907.3295v2, Lemma 5.10; the explicit chart is supplied here.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option Elab.async false
open Set
namespace RicciVerification.H3HorizontalIncidenceChart
noncomputable section
open H3TwoLeg

abbrev LineData := ℝ×(ℝ×ℝ)
abbrev PairTime := (LineData×LineData)×ℝ
abbrev BridgeData := (CoordinatePoint×Horizontal)×Horizontal

def linePoint (l : LineData) (t : ℝ) : CoordinatePoint :=
  ((t,l.1*t+l.2.1),l.2.2+l.1*t^2/2)

def coordinateExp (v : Horizontal) : CoordinatePoint :=
  ((v.1,v.2),v.1*v.2/2)

def denominator (u : PairTime) : ℝ :=
  (u.1.2.1-u.1.1.1)*u.2+(u.1.2.2.1-u.1.1.2.1)

def numerator (u : PairTime) : ℝ :=
  2*(u.1.2.2.2-u.1.1.2.2)-(u.1.2.2.1-u.1.1.2.1)*u.2

def secondParameter (u : PairTime) : ℝ := numerator u/denominator u

def discriminant (l k : LineData) : ℝ :=
  (k.2.1-l.2.1)^2+2*(k.1-l.1)*(k.2.2-l.2.2)

def forward (u : PairTime) : BridgeData :=
  let s := secondParameter u
  ((linePoint u.1.1 u.2,(u.1.1.1,u.1.2.1)),
    (s-u.2,(linePoint u.1.2 s).1.2-(linePoint u.1.1 u.2).1.2))

def inverse (q : BridgeData) : PairTime :=
  let p := q.1.1
  let a := q.1.2.1
  let A := q.1.2.2
  let v := q.2
  let t := p.1.1
  let s := t+v.1
  (((a,(p.1.2-a*t,p.2-a*t^2/2)),
    (A,(p.1.2+v.2-A*s,p.2+t*v.2+v.1*v.2/2-A*s^2/2))),t)

def sourcePatch : Set PairTime := {u | denominator u≠0}
def targetPatch : Set BridgeData := {q | q.2.2-q.1.2.2*q.2.1≠0}

theorem horizontal_connection_iff (l k : LineData) (t s : ℝ) :
    coordinateMul (linePoint l t)
      (coordinateExp (s-t,(linePoint k s).1.2-(linePoint l t).1.2))=linePoint k s ↔
    (k.1-l.1)*t*s+(k.2.1-l.2.1)*(t+s)=2*(k.2.2-l.2.2) := by
  constructor
  · intro h
    have hz := congrArg Prod.snd h
    dsimp only [coordinateMul,linePoint,coordinateExp] at hz
    nlinarith only [hz]
  · intro h
    apply Prod.ext
    · apply Prod.ext <;> dsimp only [coordinateMul,linePoint,coordinateExp] <;> ring
    · dsimp only [coordinateMul,linePoint,coordinateExp]
      nlinarith only [h]

theorem secondParameter_incidence (u : PairTime) (hu : denominator u≠0) :
    (u.1.2.1-u.1.1.1)*u.2*secondParameter u+
      (u.1.2.2.1-u.1.1.2.1)*(u.2+secondParameter u)=
        2*(u.1.2.2.2-u.1.1.2.2) := by
  have hh : secondParameter u*denominator u=numerator u :=
    div_mul_cancel₀ _ hu
  dsimp only [denominator,numerator] at hh
  nlinarith only [hh]

theorem endpoint_forward (u : PairTime) (hu : denominator u≠0) :
    coordinateMul (forward u).1.1 (coordinateExp (forward u).2)=
      linePoint u.1.2 (secondParameter u) :=
  (horizontal_connection_iff u.1.1 u.1.2 u.2 (secondParameter u)).mpr
    (secondParameter_incidence u hu)

theorem denominator_inverse (q : BridgeData) :
    denominator (inverse q)=q.2.2-q.1.2.2*q.2.1 := by
  dsimp only [denominator,inverse]
  ring

theorem numerator_inverse (q : BridgeData) :
    numerator (inverse q)=(q.1.1.1.1+q.2.1)*(q.2.2-q.1.2.2*q.2.1) := by
  dsimp only [numerator,inverse]
  ring

theorem secondParameter_inverse (q : BridgeData)
    (hq : q.2.2-q.1.2.2*q.2.1≠0) :
    secondParameter (inverse q)=q.1.1.1.1+q.2.1 := by
  rw [secondParameter,numerator_inverse,denominator_inverse]
  exact mul_div_cancel_right₀ _ hq

theorem denominator_forward (u : PairTime) :
    (forward u).2.2-(forward u).1.2.2*(forward u).2.1=denominator u := by
  dsimp only [forward,linePoint,denominator]
  ring

theorem inverse_forward (u : PairTime) (hu : denominator u≠0) :
    inverse (forward u)=u := by
  rcases u with ⟨⟨⟨a,b,c⟩,⟨A,B,C⟩⟩,t⟩
  let s := secondParameter (((a,b,c),(A,B,C)),t)
  have hh := congrArg Prod.snd
    (endpoint_forward (((a,b,c),(A,B,C)),t) hu)
  change c+a*t^2/2+(s-t)*(A*s+B-(a*t+b))/2+
    t*(A*s+B-(a*t+b))=C+A*s^2/2 at hh
  change (((a,((a*t+b)-a*t,(c+a*t^2/2)-a*t^2/2)),
    (A,((a*t+b)+(A*s+B-(a*t+b))-A*(t+(s-t)),
      (c+a*t^2/2)+t*(A*s+B-(a*t+b))+
        (s-t)*(A*s+B-(a*t+b))/2-A*(t+(s-t))^2/2))),t)=_
  ext <;> dsimp only <;> nlinarith only [hh]

theorem forward_inverse (q : BridgeData)
    (hq : q.2.2-q.1.2.2*q.2.1≠0) : forward (inverse q)=q := by
  unfold forward
  rw [secondParameter_inverse q hq]
  dsimp only [inverse,linePoint]
  ext <;> dsimp only <;> ring

theorem discriminant_inverse (q : BridgeData) :
    discriminant (inverse q).1.1 (inverse q).1.2=
      (q.2.2-q.1.2.2*q.2.1)*(q.2.2-q.1.2.1*q.2.1) := by
  dsimp only [discriminant,inverse]
  ring

theorem discriminant_forward (u : PairTime) (hu : denominator u≠0) :
    discriminant u.1.1 u.1.2=
      ((forward u).2.2-(forward u).1.2.2*(forward u).2.1)*
      ((forward u).2.2-(forward u).1.2.1*(forward u).2.1) := by
  simpa only [inverse_forward u hu] using discriminant_inverse (forward u)

theorem forward_mem (u : PairTime) (hu : u∈sourcePatch) : forward u∈targetPatch := by
  change (forward u).2.2-(forward u).1.2.2*(forward u).2.1≠0
  rw [denominator_forward]
  exact hu

theorem inverse_mem (q : BridgeData) (hq : q∈targetPatch) : inverse q∈sourcePatch := by
  change denominator (inverse q)≠0
  rw [denominator_inverse]
  exact hq

theorem contDiff_denominator : ContDiff ℝ ⊤ denominator := by
  unfold denominator
  fun_prop

theorem contDiff_numerator : ContDiff ℝ ⊤ numerator := by
  unfold numerator
  fun_prop

theorem contDiff_inverse : ContDiff ℝ ⊤ inverse := by
  unfold inverse
  fun_prop

theorem sourcePatch_isOpen : IsOpen sourcePatch :=
  (isOpen_ne (x:=(0 : ℝ))).preimage contDiff_denominator.continuous

theorem targetPatch_isOpen : IsOpen targetPatch := by
  change IsOpen ((fun q : BridgeData => q.2.2-q.1.2.2*q.2.1) ⁻¹' {x : ℝ | x≠0})
  exact (isOpen_ne (x:=(0 : ℝ))).preimage (by fun_prop)

theorem contDiffOn_secondParameter : ContDiffOn ℝ ⊤ secondParameter sourcePatch :=
  contDiff_numerator.contDiffOn.div contDiff_denominator.contDiffOn (fun _ hu => hu)

theorem contDiffOn_forward : ContDiffOn ℝ ⊤ forward sourcePatch := by
  have hp : ContDiff ℝ ⊤ (fun u : PairTime => linePoint u.1.1 u.2) := by
    unfold linePoint
    fun_prop
  have hab : ContDiff ℝ ⊤ (fun u : PairTime => (u.1.1.1,u.1.2.1)) := by fun_prop
  have ht : ContDiff ℝ ⊤ (fun u : PairTime => u.2) := by fun_prop
  have hA : ContDiff ℝ ⊤ (fun u : PairTime => u.1.2.1) := by fun_prop
  have hB : ContDiff ℝ ⊤ (fun u : PairTime => u.1.2.2.1) := by fun_prop
  have hy : ContDiff ℝ ⊤ (fun u : PairTime => (linePoint u.1.1 u.2).1.2) := by
    unfold linePoint
    fun_prop
  exact (hp.contDiffOn.prodMk hab.contDiffOn).prodMk
    ((contDiffOn_secondParameter.sub ht.contDiffOn).prodMk
      (((hA.contDiffOn.mul contDiffOn_secondParameter).add hB.contDiffOn).sub hy.contDiffOn))

def patchHomeomorph : sourcePatch ≃ₜ targetPatch where
  toFun u := ⟨forward u.val,forward_mem u.val u.property⟩
  invFun q := ⟨inverse q.val,inverse_mem q.val q.property⟩
  left_inv u := by
    apply Subtype.ext
    exact inverse_forward u.val u.property
  right_inv q := by
    apply Subtype.ext
    exact forward_inverse q.val q.property
  continuous_toFun := contDiffOn_forward.continuousOn.domRestrict.subtype_mk _
  continuous_invFun :=
    (contDiff_inverse.continuous.comp continuous_subtypeVal).subtype_mk _

theorem patchHomeomorph_apply (u : sourcePatch) :
    (patchHomeomorph u : BridgeData)=forward u.val := rfl

theorem patchHomeomorph_symm_apply (q : targetPatch) :
    (patchHomeomorph.symm q : PairTime)=inverse q.val := rfl

end
end RicciVerification.H3HorizontalIncidenceChart

#print axioms RicciVerification.H3HorizontalIncidenceChart.LineData
#print axioms RicciVerification.H3HorizontalIncidenceChart.PairTime
#print axioms RicciVerification.H3HorizontalIncidenceChart.BridgeData
#print axioms RicciVerification.H3HorizontalIncidenceChart.linePoint
#print axioms RicciVerification.H3HorizontalIncidenceChart.coordinateExp
#print axioms RicciVerification.H3HorizontalIncidenceChart.denominator
#print axioms RicciVerification.H3HorizontalIncidenceChart.numerator
#print axioms RicciVerification.H3HorizontalIncidenceChart.secondParameter
#print axioms RicciVerification.H3HorizontalIncidenceChart.discriminant
#print axioms RicciVerification.H3HorizontalIncidenceChart.forward
#print axioms RicciVerification.H3HorizontalIncidenceChart.inverse
#print axioms RicciVerification.H3HorizontalIncidenceChart.sourcePatch
#print axioms RicciVerification.H3HorizontalIncidenceChart.targetPatch
#print axioms RicciVerification.H3HorizontalIncidenceChart.horizontal_connection_iff
#print axioms RicciVerification.H3HorizontalIncidenceChart.secondParameter_incidence
#print axioms RicciVerification.H3HorizontalIncidenceChart.endpoint_forward
#print axioms RicciVerification.H3HorizontalIncidenceChart.denominator_inverse
#print axioms RicciVerification.H3HorizontalIncidenceChart.numerator_inverse
#print axioms RicciVerification.H3HorizontalIncidenceChart.secondParameter_inverse
#print axioms RicciVerification.H3HorizontalIncidenceChart.denominator_forward
#print axioms RicciVerification.H3HorizontalIncidenceChart.inverse_forward
#print axioms RicciVerification.H3HorizontalIncidenceChart.forward_inverse
#print axioms RicciVerification.H3HorizontalIncidenceChart.discriminant_inverse
#print axioms RicciVerification.H3HorizontalIncidenceChart.discriminant_forward
#print axioms RicciVerification.H3HorizontalIncidenceChart.forward_mem
#print axioms RicciVerification.H3HorizontalIncidenceChart.inverse_mem
#print axioms RicciVerification.H3HorizontalIncidenceChart.contDiff_denominator
#print axioms RicciVerification.H3HorizontalIncidenceChart.contDiff_numerator
#print axioms RicciVerification.H3HorizontalIncidenceChart.contDiff_inverse
#print axioms RicciVerification.H3HorizontalIncidenceChart.sourcePatch_isOpen
#print axioms RicciVerification.H3HorizontalIncidenceChart.targetPatch_isOpen
#print axioms RicciVerification.H3HorizontalIncidenceChart.contDiffOn_secondParameter
#print axioms RicciVerification.H3HorizontalIncidenceChart.contDiffOn_forward
#print axioms RicciVerification.H3HorizontalIncidenceChart.patchHomeomorph
#print axioms RicciVerification.H3HorizontalIncidenceChart.patchHomeomorph_apply
#print axioms RicciVerification.H3HorizontalIncidenceChart.patchHomeomorph_symm_apply
