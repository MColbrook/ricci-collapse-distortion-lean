module

public import RicciVerification.H3TwoLegTopology
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Complementary first-leg-x chart for the actual two-leg H3 endpoint.

This is an authorized, exclusive, unexecuted draft authored by the Codex AI
agent source_inventory, with earlier planning/source-review participation.
The author is excluded from independent complete-body reviews of this authored
module. No Lean, SSH, native checks, native logs or Comparator were run by the
author. It adapts the explicitly credited mathematical_review AI draft and
primary elaboration work in H3TwoLegChart and H3TwoLegTopology; those original
provenance and canonical Apache 2.0 attributions are retained.

The endpoint is EXACTLY the owned endpoint p v w for the actual nonsymmetric
source product, at arbitrary fixed p. The new mark is vx=a. With
sx=g.x-p.x, sy=g.y-p.y, C(g)=2*g.z-g.x*g.y and
Cdelta=(C(g)-C(p))-(p.x*sy-p.y*sx), the inverse recovers
vy=(a*sy-Cdelta)/sx, wx=sx-a and wy=sy-vy.
The sign is proved from the actual endpoint_doubledSymmetric identity.

The two algebraic inverse identities retain the nonzero-total-x domain.
Patch equivalences themselves hold for all inputs, including zero denominators
under total real division. The ordinary product-coordinate forward map is
polynomial and globally smooth; the inverse is smooth on its actual open
nonzero-x patch. The actual subtype homeomorphism has both continuity fields
proved from these maps. No topology instance is installed on raw
HeisenbergPoint.

The final cover lemmas combine this x-patch with the EXISTING y-patch and cover
all nonzero total horizontal displacement, on both source and target. They do
not assert a global inverse when total horizontal displacement vanishes.
Canonical product equivalences, continuous scalar operations, finite sums,
ContDiffOn division, ring normalization, linear arithmetic and homeomorphism
interfaces retain their original pinned Lean/Mathlib author/license notices
through the explicit imports and their implementations. No Jacobian, null
transfer, positive-measure incidence, phase propagation, convexity or
classification theorem is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set

namespace RicciVerification.H3TwoLegXChart
noncomputable section
open H3TwoLeg

/-- Actual marked endpoint, retaining the first-leg X coordinate. -/
def augmented (p : HeisenbergPoint 1) (u : Legs) : MarkedEndpoint :=
  (endpoint p u.1 u.2,u.1.1)

def centralGap (p g : HeisenbergPoint 1) : ℝ :=
  doubledSymmetric g-doubledSymmetric p-
    (p.x 0*(g.y 0-p.y 0)-p.y 0*(g.x 0-p.x 0))

def recoverSecond (p g : HeisenbergPoint 1) (a : ℝ) : ℝ :=
  (a*(g.y 0-p.y 0)-centralGap p g)/(g.x 0-p.x 0)

def inverse (p : HeisenbergPoint 1) (ga : MarkedEndpoint) : Legs :=
  let g := ga.1
  let a := ga.2
  let sx := g.x 0-p.x 0
  let sy := g.y 0-p.y 0
  let b := recoverSecond p g a
  ((a,b),(sx-a,sy-b))

theorem centralGap_endpoint (p : HeisenbergPoint 1) (v w : Horizontal) :
    centralGap p (endpoint p v w)=v.1*w.2-v.2*w.1 := by
  unfold centralGap
  rw [endpoint_doubledSymmetric,endpoint_x_sub,endpoint_y_sub]
  ring

theorem recoverSecond_endpoint (p : HeisenbergPoint 1) (v w : Horizontal)
    (h : v.1+w.1≠0) : recoverSecond p (endpoint p v w) v.1=v.2 := by
  unfold recoverSecond
  rw [centralGap_endpoint,endpoint_x_sub,endpoint_y_sub]
  apply (div_eq_iff h).2
  ring

theorem inverse_augmented (p : HeisenbergPoint 1) (u : Legs)
    (h : u.1.1+u.2.1≠0) : inverse p (augmented p u)=u := by
  rcases u with ⟨v,w⟩
  change ((v.1,recoverSecond p (endpoint p v w) v.1),
    ((endpoint p v w).x 0-p.x 0-v.1,
      (endpoint p v w).y 0-p.y 0-recoverSecond p (endpoint p v w) v.1))=(v,w)
  simp only [recoverSecond_endpoint p v w h,endpoint_x_sub,endpoint_y_sub]
  apply Prod.ext
  · exact Prod.ext rfl rfl
  · apply Prod.ext <;> dsimp only <;> ring

theorem augmented_inverse (p : HeisenbergPoint 1) (ga : MarkedEndpoint)
    (h : ga.1.x 0-p.x 0≠0) : augmented p (inverse p ga)=ga := by
  rcases ga with ⟨g,a⟩
  let sx := g.x 0-p.x 0
  let sy := g.y 0-p.y 0
  let b := recoverSecond p g a
  have hb : b*sx=a*sy-centralGap p g := by
    dsimp only [b,sx,sy,recoverSecond]
    exact div_mul_cancel₀ _ h
  have hx : (endpoint p (a,b) (sx-a,sy-b)).x 0=g.x 0 := by
    dsimp [endpoint,heisenbergMul,horizontalExp,sx]
    ring
  have hy : (endpoint p (a,b) (sx-a,sy-b)).y 0=g.y 0 := by
    dsimp [endpoint,heisenbergMul,horizontalExp,sy]
    ring
  have hD : doubledSymmetric (endpoint p (a,b) (sx-a,sy-b))=doubledSymmetric g := by
    rw [endpoint_doubledSymmetric]
    dsimp only
    calc
      _=doubledSymmetric p+p.x 0*sy-p.y 0*sx+a*sy-b*sx := by ring
      _=doubledSymmetric g := by
        rw [hb]
        dsimp only [centralGap,sx,sy]
        ring
  have hz : (endpoint p (a,b) (sx-a,sy-b)).z=g.z := by
    unfold doubledSymmetric at hD
    rw [hx,hy] at hD
    linarith only [hD]
  have hpoint : endpoint p (a,b) (sx-a,sy-b)=g := by
    apply HeisenbergPoint.ext
    · funext i
      have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hi] using hx
    · funext i
      have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hi] using hy
    · exact hz
  change (endpoint p (a,b) (sx-a,sy-b),a)=(g,a)
  exact Prod.ext hpoint rfl

theorem augmented_patch_iff (p : HeisenbergPoint 1) (u : Legs) :
    ((augmented p u).1.x 0-p.x 0≠0) ↔ u.1.1+u.2.1≠0 := by
  change ((endpoint p u.1 u.2).x 0-p.x 0≠0) ↔ u.1.1+u.2.1≠0
  rw [endpoint_x_sub]

theorem inverse_patch_iff (p : HeisenbergPoint 1) (ga : MarkedEndpoint) :
    ((inverse p ga).1.1+(inverse p ga).2.1≠0) ↔ ga.1.x 0-p.x 0≠0 := by
  have he : (inverse p ga).1.1+(inverse p ga).2.1=ga.1.x 0-p.x 0 := by
    dsimp only [inverse]
    ring
  rw [he]

def coordinateAugmented (p : HeisenbergPoint 1) (u : Legs) : CoordinateMarkedEndpoint :=
  markedCoordinates (augmented p u)

def coordinateInverse (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : Legs :=
  inverse p (markedCoordinates.symm c)

def coordinateCentralGap (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : ℝ :=
  (2*c.1.2-c.1.1.1*c.1.1.2)-doubledSymmetric p-
    (p.x 0*(c.1.1.2-p.y 0)-p.y 0*(c.1.1.1-p.x 0))

def coordinateNumerator (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : ℝ :=
  c.2*(c.1.1.2-p.y 0)-coordinateCentralGap p c

def coordinateDenominator (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : ℝ :=
  c.1.1.1-p.x 0

def coordinateRecoverSecond (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) : ℝ :=
  coordinateNumerator p c/coordinateDenominator p c

def sourcePatch : Set Legs := {u | u.1.1+u.2.1≠0}

def targetPatch (p : HeisenbergPoint 1) : Set CoordinateMarkedEndpoint :=
  {c | coordinateDenominator p c≠0}

theorem coordinateAugmented_formula (p : HeisenbergPoint 1) (u : Legs) :
    coordinateAugmented p u=
      (((p.x 0+u.1.1+u.2.1,p.y 0+u.1.2+u.2.2),
        p.z+u.1.1*u.1.2/2+p.x 0*u.1.2+
          u.2.1*u.2.2/2+(p.x 0+u.1.1)*u.2.2),u.1.1) := by
  change ((((endpoint p u.1 u.2).x 0,(endpoint p u.1 u.2).y 0),
    (endpoint p u.1 u.2).z),u.1.1)=_
  simp only [endpoint,heisenbergMul,horizontalExp,Fin.sum_univ_one]

theorem coordinateInverse_formula (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) :
    coordinateInverse p c=((c.2,coordinateRecoverSecond p c),
      (c.1.1.1-p.x 0-c.2,c.1.1.2-p.y 0-coordinateRecoverSecond p c)) := rfl

theorem coordinateAugmented_mem (p : HeisenbergPoint 1) {u : Legs} (hu : u∈sourcePatch) :
    coordinateAugmented p u∈targetPatch p := by
  change (augmented p u).1.x 0-p.x 0≠0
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
  have h : (markedCoordinates.symm c).1.x 0-p.x 0≠0 := hc
  unfold coordinateAugmented coordinateInverse
  rw [augmented_inverse p _ h,Equiv.apply_symm_apply]

theorem contDiff_coordinateAugmented (p : HeisenbergPoint 1) :
    ContDiff ℝ ⊤ (coordinateAugmented p) := by
  change ContDiff ℝ ⊤ (fun u : Legs => coordinateAugmented p u)
  simp_rw [coordinateAugmented_formula]
  fun_prop

theorem contDiff_coordinateCentralGap (p : HeisenbergPoint 1) :
    ContDiff ℝ ⊤ (coordinateCentralGap p) := by
  unfold coordinateCentralGap
  fun_prop

theorem contDiff_coordinateNumerator (p : HeisenbergPoint 1) :
    ContDiff ℝ ⊤ (coordinateNumerator p) := by
  unfold coordinateNumerator coordinateCentralGap
  fun_prop

theorem contDiff_coordinateDenominator (p : HeisenbergPoint 1) :
    ContDiff ℝ ⊤ (coordinateDenominator p) := by
  unfold coordinateDenominator
  fun_prop

theorem sourcePatch_isOpen : IsOpen sourcePatch := by
  change IsOpen ((fun u : Legs => u.1.1+u.2.1) ⁻¹' {r : ℝ | r≠0})
  exact (isOpen_ne (x:=(0 : ℝ))).preimage (by fun_prop)

theorem targetPatch_isOpen (p : HeisenbergPoint 1) : IsOpen (targetPatch p) := by
  change IsOpen ((coordinateDenominator p) ⁻¹' {r : ℝ | r≠0})
  exact (isOpen_ne (x:=(0 : ℝ))).preimage (contDiff_coordinateDenominator p).continuous

theorem contDiffOn_coordinateRecoverSecond (p : HeisenbergPoint 1) :
    ContDiffOn ℝ ⊤ (coordinateRecoverSecond p) (targetPatch p) := by
  unfold coordinateRecoverSecond
  exact (contDiff_coordinateNumerator p).contDiffOn.div
    (contDiff_coordinateDenominator p).contDiffOn (fun c hc => hc)

theorem contDiffOn_coordinateInverse (p : HeisenbergPoint 1) :
    ContDiffOn ℝ ⊤ (coordinateInverse p) (targetPatch p) := by
  have hb := contDiffOn_coordinateRecoverSecond p
  have ha : ContDiffOn ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.2) (targetPatch p) :=
    (by fun_prop : ContDiff ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.2)).contDiffOn
  have hx : ContDiffOn ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.1.1.1-p.x 0)
      (targetPatch p) :=
    (by fun_prop : ContDiff ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.1.1.1-p.x 0)).contDiffOn
  have hy : ContDiffOn ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.1.1.2-p.y 0)
      (targetPatch p) :=
    (by fun_prop : ContDiff ℝ ⊤ (fun c : CoordinateMarkedEndpoint => c.1.1.2-p.y 0)).contDiffOn
  change ContDiffOn ℝ ⊤ (fun c : CoordinateMarkedEndpoint =>
    ((c.2,coordinateRecoverSecond p c),
      (c.1.1.1-p.x 0-c.2,c.1.1.2-p.y 0-coordinateRecoverSecond p c))) (targetPatch p)
  exact (ha.prodMk hb).prodMk ((hx.sub ha).prodMk (hy.sub hb))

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

/-- The old Y patch and new X patch cover every nonzero total horizontal leg. -/
theorem sourcePatches_cover (u : Legs) :
    u.1+u.2≠(0 : Horizontal) ↔ u∈H3TwoLeg.sourcePatch ∨ u∈sourcePatch := by
  constructor
  · intro h
    by_cases hx : u.1.1+u.2.1=0
    · left
      change u.1.2+u.2.2≠0
      intro hy
      apply h
      exact Prod.ext hx hy
    · right
      exact hx
  · intro h hzero
    have hx : u.1.1+u.2.1=0 := congrArg Prod.fst hzero
    have hy : u.1.2+u.2.2=0 := congrArg Prod.snd hzero
    rcases h with hy' | hx'
    · exact hy' hy
    · exact hx' hx

/-- On marked coordinate targets the two domains cover every nonzero horizontal
displacement from the arbitrary fixed basepoint. The mark itself is unrestricted. -/
theorem targetPatches_cover (p : HeisenbergPoint 1) (c : CoordinateMarkedEndpoint) :
    (c.1.1.1-p.x 0,c.1.1.2-p.y 0)≠(0 : Horizontal) ↔
      c∈H3TwoLeg.targetPatch p ∨ c∈targetPatch p := by
  constructor
  · intro h
    by_cases hx : c.1.1.1-p.x 0=0
    · left
      change c.1.1.2-p.y 0≠0
      intro hy
      apply h
      exact Prod.ext hx hy
    · right
      exact hx
  · intro h hzero
    have hx : c.1.1.1-p.x 0=0 := congrArg Prod.fst hzero
    have hy : c.1.1.2-p.y 0=0 := congrArg Prod.snd hzero
    rcases h with hy' | hx'
    · exact hy' hy
    · exact hx' hx

end
end RicciVerification.H3TwoLegXChart

#print axioms RicciVerification.H3TwoLegXChart.augmented
#print axioms RicciVerification.H3TwoLegXChart.centralGap
#print axioms RicciVerification.H3TwoLegXChart.recoverSecond
#print axioms RicciVerification.H3TwoLegXChart.inverse
#print axioms RicciVerification.H3TwoLegXChart.centralGap_endpoint
#print axioms RicciVerification.H3TwoLegXChart.recoverSecond_endpoint
#print axioms RicciVerification.H3TwoLegXChart.inverse_augmented
#print axioms RicciVerification.H3TwoLegXChart.augmented_inverse
#print axioms RicciVerification.H3TwoLegXChart.augmented_patch_iff
#print axioms RicciVerification.H3TwoLegXChart.inverse_patch_iff
#print axioms RicciVerification.H3TwoLegXChart.coordinateAugmented
#print axioms RicciVerification.H3TwoLegXChart.coordinateInverse
#print axioms RicciVerification.H3TwoLegXChart.coordinateCentralGap
#print axioms RicciVerification.H3TwoLegXChart.coordinateNumerator
#print axioms RicciVerification.H3TwoLegXChart.coordinateDenominator
#print axioms RicciVerification.H3TwoLegXChart.coordinateRecoverSecond
#print axioms RicciVerification.H3TwoLegXChart.sourcePatch
#print axioms RicciVerification.H3TwoLegXChart.targetPatch
#print axioms RicciVerification.H3TwoLegXChart.coordinateAugmented_formula
#print axioms RicciVerification.H3TwoLegXChart.coordinateInverse_formula
#print axioms RicciVerification.H3TwoLegXChart.coordinateAugmented_mem
#print axioms RicciVerification.H3TwoLegXChart.coordinateInverse_mem
#print axioms RicciVerification.H3TwoLegXChart.coordinateInverse_coordinateAugmented
#print axioms RicciVerification.H3TwoLegXChart.coordinateAugmented_coordinateInverse
#print axioms RicciVerification.H3TwoLegXChart.contDiff_coordinateAugmented
#print axioms RicciVerification.H3TwoLegXChart.contDiff_coordinateCentralGap
#print axioms RicciVerification.H3TwoLegXChart.contDiff_coordinateNumerator
#print axioms RicciVerification.H3TwoLegXChart.contDiff_coordinateDenominator
#print axioms RicciVerification.H3TwoLegXChart.sourcePatch_isOpen
#print axioms RicciVerification.H3TwoLegXChart.targetPatch_isOpen
#print axioms RicciVerification.H3TwoLegXChart.contDiffOn_coordinateRecoverSecond
#print axioms RicciVerification.H3TwoLegXChart.contDiffOn_coordinateInverse
#print axioms RicciVerification.H3TwoLegXChart.continuous_coordinateInverse_patch
#print axioms RicciVerification.H3TwoLegXChart.augmentedPatchHomeomorph
#print axioms RicciVerification.H3TwoLegXChart.augmentedPatchHomeomorph_apply
#print axioms RicciVerification.H3TwoLegXChart.augmentedPatchHomeomorph_symm_apply
#print axioms RicciVerification.H3TwoLegXChart.sourcePatches_cover
#print axioms RicciVerification.H3TwoLegXChart.targetPatches_cover
