module

public import RicciVerification.H3TwoLegChart
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! Actual two-leg endpoint coordinates on a nonzero y-displacement patch.
This implements a separately identified unexecuted mathematical_review AI
 draft; its author is excluded from independent complete-body reviews.
The algebraic source point type receives no global topological instance.
The product coordinate spaces use their ordinary product topology/norm.
No CC-topology identification, null transfer or classification is asserted.
Canonical equivalence, homeomorphism, calculus and fun_prop proofs retain
original author and Apache2 attribution, recorded in the reuse manifest. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set
open scoped BigOperators
namespace RicciVerification.H3TwoLeg
noncomputable section

abbrev CoordinatePoint := (ℝ × ℝ) × ℝ
abbrev CoordinateMarkedEndpoint := CoordinatePoint × ℝ

def pointCoordinates : HeisenbergPoint 1 ≃ CoordinatePoint where
  toFun g := ((g.x 0,g.y 0),g.z)
  invFun c := ⟨fun _ => c.1.1,fun _ => c.1.2,c.2⟩
  left_inv := by
    intro g
    apply HeisenbergPoint.ext
    · funext i
      exact congrArg g.x (Subsingleton.elim (0 : Fin 1) i)
    · funext i
      exact congrArg g.y (Subsingleton.elim (0 : Fin 1) i)
    · rfl
  right_inv := by
    rintro ⟨⟨x,y⟩,z⟩
    rfl

def markedCoordinates : MarkedEndpoint ≃ CoordinateMarkedEndpoint :=
  pointCoordinates.prodCongr (Equiv.refl ℝ)

def coordinateMul (a b : CoordinatePoint) : CoordinatePoint :=
  ((a.1.1+b.1.1,a.1.2+b.1.2),a.2+b.2+a.1.1*b.1.2)

theorem pointCoordinates_mul (g h : HeisenbergPoint 1) :
    pointCoordinates (heisenbergMul g h)=
      coordinateMul (pointCoordinates g) (pointCoordinates h) := by
  change ((g.x 0+h.x 0,g.y 0+h.y 0),g.z+h.z+∑i : Fin 1,g.x i*h.y i)=
    ((g.x 0+h.x 0,g.y 0+h.y 0),g.z+h.z+g.x 0*h.y 0)
  simp only [Fin.sum_univ_one]

theorem pointCoordinates_horizontalExp (v : Horizontal) :
    pointCoordinates (horizontalExp v)=((v.1,v.2),v.1*v.2/2) := rfl

def coordinateAugmented (p : HeisenbergPoint 1) (u : Legs) : CoordinateMarkedEndpoint :=
  markedCoordinates (augmented p u)

def coordinateInverse (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : Legs :=
  inverse p (markedCoordinates.symm c)

def coordinateNumerator (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : ℝ :=
  (2*c.1.2-c.1.1.1*c.1.1.2)-doubledSymmetric p-
    (p.x 0*(c.1.1.2-p.y 0)-p.y 0*(c.1.1.1-p.x 0))+
    c.2*(c.1.1.1-p.x 0)

def coordinateDenominator (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : ℝ :=
  c.1.1.2-p.y 0

def coordinateRecoverFirst (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : ℝ :=
  coordinateNumerator p c/coordinateDenominator p c

def sourcePatch : Set Legs := {u | u.1.2+u.2.2≠0}

def targetPatch (p : HeisenbergPoint 1) : Set CoordinateMarkedEndpoint :=
  {c | coordinateDenominator p c≠0}

theorem coordinateAugmented_formula (p : HeisenbergPoint 1) (u : Legs) :
    coordinateAugmented p u=
      (((p.x 0+u.1.1+u.2.1,p.y 0+u.1.2+u.2.2),
        p.z+u.1.1*u.1.2/2+p.x 0*u.1.2+
          u.2.1*u.2.2/2+(p.x 0+u.1.1)*u.2.2),u.1.2) := by
  change ((((endpoint p u.1 u.2).x 0,(endpoint p u.1 u.2).y 0),
    (endpoint p u.1 u.2).z),u.1.2)=_
  simp only [endpoint,heisenbergMul,horizontalExp,Fin.sum_univ_one]

theorem coordinateInverse_formula (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) :
    coordinateInverse p c=((coordinateRecoverFirst p c,c.2),
      (c.1.1.1-p.x 0-coordinateRecoverFirst p c,c.1.1.2-p.y 0-c.2)) := rfl

theorem coordinateAugmented_mem (p : HeisenbergPoint 1) {u : Legs} (hu : u∈sourcePatch) :
    coordinateAugmented p u∈targetPatch p := by
  change (augmented p u).1.y 0-p.y 0≠0
  exact (augmented_patch_iff p u).2 hu

theorem coordinateInverse_mem (p : HeisenbergPoint 1) {c : CoordinateMarkedEndpoint}
    (hc : c∈targetPatch p) : coordinateInverse p c∈sourcePatch := by
  apply (inverse_patch_iff p (markedCoordinates.symm c)).2
  exact hc

theorem coordinateInverse_coordinateAugmented (p : HeisenbergPoint 1) (u : Legs)
    (hu : u∈sourcePatch) : coordinateInverse p (coordinateAugmented p u)=u := by
  unfold coordinateInverse coordinateAugmented
  rw [Equiv.symm_apply_apply]
  exact inverse_augmented p u hu

theorem coordinateAugmented_coordinateInverse (p : HeisenbergPoint 1)
    (c : CoordinateMarkedEndpoint) (hc : c∈targetPatch p) :
    coordinateAugmented p (coordinateInverse p c)=c := by
  have h : (markedCoordinates.symm c).1.y 0-p.y 0≠0 := hc
  unfold coordinateAugmented coordinateInverse
  rw [augmented_inverse p _ h,Equiv.apply_symm_apply]

theorem contDiff_coordinateAugmented (p : HeisenbergPoint 1) :
    ContDiff ℝ ⊤ (coordinateAugmented p) := by
  change ContDiff ℝ ⊤ (fun u : Legs => coordinateAugmented p u)
  simp_rw [coordinateAugmented_formula]
  fun_prop

theorem contDiff_coordinateNumerator (p : HeisenbergPoint 1) :
    ContDiff ℝ ⊤ (coordinateNumerator p) := by
  unfold coordinateNumerator
  fun_prop

theorem contDiff_coordinateDenominator (p : HeisenbergPoint 1) :
    ContDiff ℝ ⊤ (coordinateDenominator p) := by
  unfold coordinateDenominator
  fun_prop

theorem sourcePatch_isOpen : IsOpen sourcePatch := by
  change IsOpen ((fun u : Legs => u.1.2+u.2.2) ⁻¹' {r : ℝ | r≠0})
  exact (isOpen_ne (x := (0 : ℝ))).preimage (by fun_prop)

theorem targetPatch_isOpen (p : HeisenbergPoint 1) : IsOpen (targetPatch p) := by
  change IsOpen ((coordinateDenominator p) ⁻¹' {r : ℝ | r≠0})
  exact (isOpen_ne (x := (0 : ℝ))).preimage (contDiff_coordinateDenominator p).continuous

theorem contDiffOn_coordinateRecoverFirst (p : HeisenbergPoint 1) :
    ContDiffOn ℝ ⊤ (coordinateRecoverFirst p) (targetPatch p) := by
  unfold coordinateRecoverFirst
  exact (contDiff_coordinateNumerator p).contDiffOn.div
    (contDiff_coordinateDenominator p).contDiffOn (fun c hc => hc)

theorem contDiffOn_coordinateInverse (p : HeisenbergPoint 1) :
    ContDiffOn ℝ ⊤ (coordinateInverse p) (targetPatch p) := by
  have ha := contDiffOn_coordinateRecoverFirst p
  have hb : ContDiffOn ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.2) (targetPatch p) :=
    (by fun_prop : ContDiff ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.2)).contDiffOn
  have hx : ContDiffOn ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.1.1.1-p.x 0)
      (targetPatch p) :=
    (by fun_prop : ContDiff ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.1.1.1-p.x 0)).contDiffOn
  have hy : ContDiffOn ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.1.1.2-p.y 0-c.2)
      (targetPatch p) :=
    (by fun_prop : ContDiff ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.1.1.2-p.y 0-c.2)).contDiffOn
  change ContDiffOn ℝ ⊤ (fun c : CoordinateMarkedEndpoint =>
    ((coordinateRecoverFirst p c,c.2),
      (c.1.1.1-p.x 0-coordinateRecoverFirst p c,c.1.1.2-p.y 0-c.2))) (targetPatch p)
  exact (ha.prodMk hb).prodMk ((hx.sub ha).prodMk hy)

theorem continuous_coordinateInverse_patch (p : HeisenbergPoint 1) :
    Continuous (fun c : targetPatch p => coordinateInverse p (c : CoordinateMarkedEndpoint)) := by
  exact (contDiffOn_coordinateInverse p).continuousOn.domRestrict

def augmentedPatchHomeomorph (p : HeisenbergPoint 1) : sourcePatch ≃ₜ targetPatch p where
  toFun u := ⟨coordinateAugmented p (u : Legs),coordinateAugmented_mem p u.property⟩
  invFun c := ⟨coordinateInverse p (c : CoordinateMarkedEndpoint),coordinateInverse_mem p c.property⟩
  left_inv u := by
    apply Subtype.ext
    exact coordinateInverse_coordinateAugmented p (u : Legs) u.property
  right_inv c := by
    apply Subtype.ext
    exact coordinateAugmented_coordinateInverse p (c : CoordinateMarkedEndpoint) c.property
  continuous_toFun := by
    exact ((contDiff_coordinateAugmented p).continuous.comp continuous_subtype_val).subtype_mk
      (fun u : sourcePatch => coordinateAugmented_mem p u.property)
  continuous_invFun := by
    exact (continuous_coordinateInverse_patch p).subtype_mk
      (fun c : targetPatch p => coordinateInverse_mem p c.property)

theorem augmentedPatchHomeomorph_apply (p : HeisenbergPoint 1) (u : sourcePatch) :
    (augmentedPatchHomeomorph p u : CoordinateMarkedEndpoint)=coordinateAugmented p (u : Legs) := rfl

theorem augmentedPatchHomeomorph_symm_apply (p : HeisenbergPoint 1) (c : targetPatch p) :
    ((augmentedPatchHomeomorph p).symm c : Legs)=coordinateInverse p (c : CoordinateMarkedEndpoint) := rfl

end
end RicciVerification.H3TwoLeg

#print axioms RicciVerification.H3TwoLeg.CoordinatePoint
#print axioms RicciVerification.H3TwoLeg.CoordinateMarkedEndpoint
#print axioms RicciVerification.H3TwoLeg.pointCoordinates
#print axioms RicciVerification.H3TwoLeg.markedCoordinates
#print axioms RicciVerification.H3TwoLeg.coordinateMul
#print axioms RicciVerification.H3TwoLeg.pointCoordinates_mul
#print axioms RicciVerification.H3TwoLeg.pointCoordinates_horizontalExp
#print axioms RicciVerification.H3TwoLeg.coordinateAugmented
#print axioms RicciVerification.H3TwoLeg.coordinateInverse
#print axioms RicciVerification.H3TwoLeg.coordinateNumerator
#print axioms RicciVerification.H3TwoLeg.coordinateDenominator
#print axioms RicciVerification.H3TwoLeg.coordinateRecoverFirst
#print axioms RicciVerification.H3TwoLeg.sourcePatch
#print axioms RicciVerification.H3TwoLeg.targetPatch
#print axioms RicciVerification.H3TwoLeg.coordinateAugmented_formula
#print axioms RicciVerification.H3TwoLeg.coordinateInverse_formula
#print axioms RicciVerification.H3TwoLeg.coordinateAugmented_mem
#print axioms RicciVerification.H3TwoLeg.coordinateInverse_mem
#print axioms RicciVerification.H3TwoLeg.coordinateInverse_coordinateAugmented
#print axioms RicciVerification.H3TwoLeg.coordinateAugmented_coordinateInverse
#print axioms RicciVerification.H3TwoLeg.contDiff_coordinateAugmented
#print axioms RicciVerification.H3TwoLeg.contDiff_coordinateNumerator
#print axioms RicciVerification.H3TwoLeg.contDiff_coordinateDenominator
#print axioms RicciVerification.H3TwoLeg.sourcePatch_isOpen
#print axioms RicciVerification.H3TwoLeg.targetPatch_isOpen
#print axioms RicciVerification.H3TwoLeg.contDiffOn_coordinateRecoverFirst
#print axioms RicciVerification.H3TwoLeg.contDiffOn_coordinateInverse
#print axioms RicciVerification.H3TwoLeg.continuous_coordinateInverse_patch
#print axioms RicciVerification.H3TwoLeg.augmentedPatchHomeomorph
#print axioms RicciVerification.H3TwoLeg.augmentedPatchHomeomorph_apply
#print axioms RicciVerification.H3TwoLeg.augmentedPatchHomeomorph_symm_apply
