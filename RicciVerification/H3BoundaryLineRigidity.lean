module

public import RicciVerification.H3ForwardBoundaryRigidity
public import RicciVerification.H3HalfTurnPhaseForcing
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Whole-horizontal-line rigidity of the actual H3 essential boundary.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these bodies
and is excluded from independent review. Root's forward boundary propagation,
the earlier actual half-turn/forcing and coordinate/phase/flow suppliers retain
their separately recorded primary/source_inventory/mathematical_review roles.

Two distinct essential-boundary times on a literal LineData line give its WHOLE
boundary line: use Root's forward ray and the genuinely MP half-turn for the
other direction. The nonzero-X flow statement then uses the exact actual
point/direction line chart, including arbitrary signed nonzero X speed.

The remaining zero-X horizontal directions are paid by the actual quarter-turn
  Q((x,y),z)=((-y,x),z-x*y).
The central correction is essential. Q and its inverse are polynomial, preserve
the nonsymmetric source multiplication and the actual horizontal flow, and
preserve product volume. The MP proof factors Q through two actual symmetric
vertical shears and the middle horizontal negation/swap. No determinant,
symplectic-lift MP, phase transport, or reflected flag hypothesis is assumed.
The inspected general HeisenbergSymplecticLift supplier is not needed/imported.

The final theorem applies to every actual horizontal v != 0 and every base p:
two distinct real flow times in the essential boundary force every flow time
into that boundary. Both ORIGINAL nested-AE four-flag suppliers remain explicit.
No boundary plane, ordinary convexity, classification, CC identification or
Naor--Young conclusion is asserted. No global raw-H3 instance is added.

Canonical MP skew products, additive-Haar real translations, product/swap maps,
homeomorphisms and AE transport retain the pinned Mathlib Apache 2.0 credits,
including Floris van Doorn, Yury Kudryashov, Johannes Hoelzl, Mario Carneiro and
the original contributors. The vertical-shear proof adapts the separately
credited owned HeisenbergSymmetricMeasure pattern in ordinary H3 coordinates.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3BoundaryLineRigidity
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart EssentialPhase
open H3HalfTurnPhaseForcing

abbrev FourFlagsAE (F : Set CoordinatePoint) : Prop :=
  ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
    ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F p v w

theorem boundary_contains_whole_lineData_of_lt
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : FourFlagsAE F) (hflagsC : FourFlagsAE Fᶜ)
    (l : LineData) (p q : ℝ) (hpq : p<q)
    (hp : linePoint l p∈phaseBoundary (volume : Measure CoordinatePoint) F)
    (hq : linePoint l q∈phaseBoundary (volume : Measure CoordinatePoint) F) :
    ∀t : ℝ,linePoint l t∈phaseBoundary (volume : Measure CoordinatePoint) F := by
  have hforward := H3ForwardBoundaryRigidity.boundary_contains_forward_ray
    F hF hflags hflagsC l p q hpq hp hq
  have hFr : MeasurableSet (reflectedSet F) := measurableSet_reflectedSet F hF
  have hflagsR : FourFlagsAE (reflectedSet F) := ae_fourGoodFlags_reflected F hflags
  have hflagsRC : FourFlagsAE (reflectedSet F)ᶜ := by
    simpa only [reflectedSet_compl] using ae_fourGoodFlags_reflected Fᶜ hflagsC
  have hpR : linePoint (lineTurn l) (-p)∈phaseBoundary (volume : Measure CoordinatePoint)
      (reflectedSet F) := by
    simpa only [halfTurn_linePoint] using (mem_phaseBoundary_reflected F (linePoint l p)).mpr hp
  have hqR : linePoint (lineTurn l) (-q)∈phaseBoundary (volume : Measure CoordinatePoint)
      (reflectedSet F) := by
    simpa only [halfTurn_linePoint] using (mem_phaseBoundary_reflected F (linePoint l q)).mpr hq
  have hback := H3ForwardBoundaryRigidity.boundary_contains_forward_ray
    (reflectedSet F) hFr hflagsR hflagsRC (lineTurn l) (-q) (-p)
      (by linarith only [hpq]) hqR hpR
  intro t
  by_cases hpt : p≤t
  · exact hforward t hpt
  · have htR := hback (-t) (by linarith only [hpq,not_le.mp hpt])
    apply (mem_phaseBoundary_reflected F (linePoint l t)).mp
    simpa only [halfTurn_linePoint] using htR

theorem boundary_contains_whole_lineData
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : FourFlagsAE F) (hflagsC : FourFlagsAE Fᶜ)
    (l : LineData) (p q : ℝ) (hpq : p≠q)
    (hp : linePoint l p∈phaseBoundary (volume : Measure CoordinatePoint) F)
    (hq : linePoint l q∈phaseBoundary (volume : Measure CoordinatePoint) F) :
    ∀t : ℝ,linePoint l t∈phaseBoundary (volume : Measure CoordinatePoint) F := by
  rcases lt_or_gt_of_ne hpq with h | h
  · exact boundary_contains_whole_lineData_of_lt F hF hflags hflagsC l p q h hp hq
  · exact boundary_contains_whole_lineData_of_lt F hF hflags hflagsC l q p h hq hp

theorem boundary_contains_flow_of_nonzero_x
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : FourFlagsAE F) (hflagsC : FourFlagsAE Fᶜ)
    (p : CoordinatePoint) (v : Horizontal) (hv : v.1≠0)
    (s t : ℝ) (hst : s≠t)
    (hs : H3CoordinateIdentification.rightFlow v s p∈phaseBoundary (volume : Measure CoordinatePoint) F)
    (ht : H3CoordinateIdentification.rightFlow v t p∈phaseBoundary (volume : Measure CoordinatePoint) F) :
    ∀u : ℝ,H3CoordinateIdentification.rightFlow v u p∈phaseBoundary (volume : Measure CoordinatePoint) F := by
  let l := H3PointDirectionLineCoordinates.lineParameters p v
  have hst' : p.1.1+s*v.1≠p.1.1+t*v.1 := by
    intro he
    have hm : (s-t)*v.1=0 := by nlinarith only [he]
    have hz : s-t=0 := (mul_eq_zero.mp hm).resolve_right hv
    exact hst (sub_eq_zero.mp hz)
  have hs' : linePoint l (p.1.1+s*v.1)∈phaseBoundary (volume : Measure CoordinatePoint) F := by
    simpa only [H3PointDirectionLineCoordinates.rightFlow_linePoint p v s hv] using hs
  have ht' : linePoint l (p.1.1+t*v.1)∈phaseBoundary (volume : Measure CoordinatePoint) F := by
    simpa only [H3PointDirectionLineCoordinates.rightFlow_linePoint p v t hv] using ht
  have hall := boundary_contains_whole_lineData F hF hflags hflagsC l _ _ hst' hs' ht'
  intro u
  rw [H3PointDirectionLineCoordinates.rightFlow_linePoint p v u hv]
  exact hall (p.1.1+u*v.1)

def quarterHorizontal (v : Horizontal) : Horizontal := (-v.2,v.1)
def inverseQuarterHorizontal (v : Horizontal) : Horizontal := (v.2,-v.1)
def quarterTurn (p : CoordinatePoint) : CoordinatePoint := ((-p.1.2,p.1.1),p.2-p.1.1*p.1.2)
def inverseQuarterTurn (p : CoordinatePoint) : CoordinatePoint :=
  ((p.1.2,-p.1.1),p.2-p.1.1*p.1.2)
def toOldSymmetric (p : CoordinatePoint) : CoordinatePoint :=
  (p.1,p.2-p.1.1*p.1.2/2)
def fromOldSymmetric (p : CoordinatePoint) : CoordinatePoint :=
  (p.1,p.2+p.1.1*p.1.2/2)

theorem quarterHorizontal_inverse (v : Horizontal) :
    quarterHorizontal (inverseQuarterHorizontal v)=v := by
  ext <;> simp [quarterHorizontal,inverseQuarterHorizontal]

theorem inverseQuarterHorizontal_quarter (v : Horizontal) :
    inverseQuarterHorizontal (quarterHorizontal v)=v := by
  ext <;> simp [quarterHorizontal,inverseQuarterHorizontal]

theorem quarterTurn_inverse (p : CoordinatePoint) :
    quarterTurn (inverseQuarterTurn p)=p := by
  ext <;> dsimp only [quarterTurn,inverseQuarterTurn] <;> ring

theorem inverseQuarterTurn_quarter (p : CoordinatePoint) :
    inverseQuarterTurn (quarterTurn p)=p := by
  ext <;> dsimp only [quarterTurn,inverseQuarterTurn] <;> ring

theorem contDiff_quarterTurn : ContDiff ℝ ⊤ quarterTurn := by
  unfold quarterTurn
  fun_prop

theorem contDiff_inverseQuarterTurn : ContDiff ℝ ⊤ inverseQuarterTurn := by
  unfold inverseQuarterTurn
  fun_prop

def quarterTurnHomeomorph : CoordinatePoint≃ₜCoordinatePoint where
  toFun := quarterTurn
  invFun := inverseQuarterTurn
  left_inv := inverseQuarterTurn_quarter
  right_inv := quarterTurn_inverse
  continuous_toFun := contDiff_quarterTurn.continuous
  continuous_invFun := contDiff_inverseQuarterTurn.continuous

theorem quarterHorizontal_measurePreserving :
    MeasurePreserving quarterHorizontal (volume : Measure Horizontal) (volume : Measure Horizontal) := by
  have h := (timeNeg_measurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))).comp
    (Measure.measurePreserving_swap (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ)))
  exact h

theorem inverseQuarterHorizontal_measurePreserving :
    MeasurePreserving inverseQuarterHorizontal (volume : Measure Horizontal) (volume : Measure Horizontal) := by
  have h := (Measure.measurePreserving_swap (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))).comp
    (timeNeg_measurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ)))
  exact h

/-- Exact ordinary-coordinate vertical skew product; only the real fibre is translated. -/
theorem oldVerticalShift_measurePreserving (b : Horizontal→ℝ) (hb : Measurable b) :
    MeasurePreserving (fun p : CoordinatePoint => (p.1,p.2+b p.1))
      (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) := by
  have hgm : Measurable (Function.uncurry (fun (h : Horizontal) (z : ℝ) => z+b h)) :=
    measurable_snd.add (hb.comp measurable_fst)
  have hg : ∀ᵐ h : Horizontal ∂volume,
      (volume : Measure ℝ).map (fun z : ℝ => z+b h)=(volume : Measure ℝ) :=
    Filter.Eventually.of_forall
      (fun h => (measurePreserving_add_right (volume : Measure ℝ) (b h)).map_eq)
  change MeasurePreserving (fun p : Horizontal×ℝ => (p.1,p.2+b p.1))
    ((volume : Measure Horizontal).prod (volume : Measure ℝ))
    ((volume : Measure Horizontal).prod (volume : Measure ℝ))
  exact (MeasurePreserving.id (volume : Measure Horizontal)).skew_product hgm hg

theorem toOldSymmetric_measurePreserving :
    MeasurePreserving toOldSymmetric (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) := by
  have hb : Measurable (fun h : Horizontal => -(h.1*h.2/2)) := by fun_prop
  have h := oldVerticalShift_measurePreserving (fun h => -(h.1*h.2/2)) hb
  change MeasurePreserving
    (fun p : CoordinatePoint => (p.1,p.2-p.1.1*p.1.2/2))
    (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint)
  simpa only [sub_eq_add_neg] using h

theorem fromOldSymmetric_measurePreserving :
    MeasurePreserving fromOldSymmetric (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) := by
  exact oldVerticalShift_measurePreserving (fun h => h.1*h.2/2) (by fun_prop)

theorem quarterTurn_eq_shears :
    quarterTurn=fromOldSymmetric ∘ (Prod.map quarterHorizontal id) ∘ toOldSymmetric := by
  funext p
  ext <;> dsimp only [quarterTurn,toOldSymmetric,fromOldSymmetric,quarterHorizontal,
    Function.comp_def,Prod.map_apply,id_eq] <;> ring

theorem inverseQuarterTurn_eq_shears :
    inverseQuarterTurn=fromOldSymmetric ∘ (Prod.map inverseQuarterHorizontal id) ∘ toOldSymmetric := by
  funext p
  ext <;> dsimp only [inverseQuarterTurn,toOldSymmetric,fromOldSymmetric,inverseQuarterHorizontal,
    Function.comp_def,Prod.map_apply,id_eq] <;> ring

theorem quarterTurn_measurePreserving :
    MeasurePreserving quarterTurn (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) := by
  rw [quarterTurn_eq_shears]
  exact fromOldSymmetric_measurePreserving.comp
    ((quarterHorizontal_measurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))).comp
      toOldSymmetric_measurePreserving)

theorem inverseQuarterTurn_measurePreserving :
    MeasurePreserving inverseQuarterTurn (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) := by
  rw [inverseQuarterTurn_eq_shears]
  exact fromOldSymmetric_measurePreserving.comp
    ((inverseQuarterHorizontal_measurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))).comp
      toOldSymmetric_measurePreserving)

theorem quarterTurn_coordinateMul (p q : CoordinatePoint) :
    quarterTurn (coordinateMul p q)=coordinateMul (quarterTurn p) (quarterTurn q) := by
  ext <;> dsimp only [quarterTurn,coordinateMul] <;> ring

theorem quarterTurn_rightFlow (v : Horizontal) (t : ℝ) (p : CoordinatePoint) :
    quarterTurn (H3CoordinateIdentification.rightFlow v t p)=
      H3CoordinateIdentification.rightFlow (quarterHorizontal v) t (quarterTurn p) := by
  ext <;> simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,quarterTurn,quarterHorizontal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem inverseQuarterTurn_rightFlow (v : Horizontal) (t : ℝ) (p : CoordinatePoint) :
    inverseQuarterTurn (H3CoordinateIdentification.rightFlow v t p)=
      H3CoordinateIdentification.rightFlow (inverseQuarterHorizontal v) t (inverseQuarterTurn p) := by
  ext <;> simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,inverseQuarterTurn,inverseQuarterHorizontal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

def rotatedSet (F : Set CoordinatePoint) : Set CoordinatePoint := quarterTurnHomeomorph '' F

theorem rotatedSet_eq_preimage (F : Set CoordinatePoint) :
    rotatedSet F=inverseQuarterTurn ⁻¹' F := by
  ext p
  constructor
  · rintro ⟨q,hq,hqp⟩
    change quarterTurn q=p at hqp
    change inverseQuarterTurn p∈F
    rw [←hqp,inverseQuarterTurn_quarter]
    exact hq
  · intro hp
    exact ⟨inverseQuarterTurn p,hp,quarterTurn_inverse p⟩

theorem rotatedSet_compl (F : Set CoordinatePoint) :
    rotatedSet Fᶜ=(rotatedSet F)ᶜ := quarterTurnHomeomorph.image_compl F

theorem measurableSet_rotatedSet (F : Set CoordinatePoint) (hF : MeasurableSet F) :
    MeasurableSet (rotatedSet F) := by
  rw [rotatedSet_eq_preimage]
  exact hF.preimage contDiff_inverseQuarterTurn.continuous.measurable

theorem mem_rotatedSet (F : Set CoordinatePoint) (p : CoordinatePoint) :
    p∈rotatedSet F ↔ inverseQuarterTurn p∈F := by
  rw [rotatedSet_eq_preimage]
  rfl

theorem phaseInterior_rotated (F : Set CoordinatePoint) :
    phaseInterior (volume : Measure CoordinatePoint) (rotatedSet F)=
      quarterTurnHomeomorph '' phaseInterior (volume : Measure CoordinatePoint) F :=
  EssentialPhaseTransport.phaseInterior_image quarterTurnHomeomorph volume volume
    quarterTurn_measurePreserving inverseQuarterTurn_measurePreserving F

theorem mem_phaseInterior_rotated (F : Set CoordinatePoint) (p : CoordinatePoint) :
    quarterTurn p∈phaseInterior (volume : Measure CoordinatePoint) (rotatedSet F) ↔
      p∈phaseInterior (volume : Measure CoordinatePoint) F := by
  rw [phaseInterior_rotated]
  constructor
  · rintro ⟨q,hq,hqp⟩
    have he : q=p := quarterTurnHomeomorph.injective hqp
    exact he ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem mem_phaseSupport_rotated (F : Set CoordinatePoint) (p : CoordinatePoint) :
    quarterTurn p∈phaseSupport (volume : Measure CoordinatePoint) (rotatedSet F) ↔
      p∈phaseSupport (volume : Measure CoordinatePoint) F := by
  simp only [support_eq_compl_phaseInterior_compl,←rotatedSet_compl]
  exact not_congr (mem_phaseInterior_rotated Fᶜ p)

theorem mem_phaseBoundary_rotated (F : Set CoordinatePoint) (p : CoordinatePoint) :
    quarterTurn p∈phaseBoundary (volume : Measure CoordinatePoint) (rotatedSet F) ↔
      p∈phaseBoundary (volume : Measure CoordinatePoint) F := by
  unfold phaseBoundary
  simp only [Set.mem_inter_iff,←rotatedSet_compl,mem_phaseSupport_rotated]

theorem lineCut_rotated (F : Set CoordinatePoint) (v : Horizontal) (p : CoordinatePoint) :
    H3CoordinateIdentification.lineCut (rotatedSet F) v p=
      H3CoordinateIdentification.lineCut F (inverseQuarterHorizontal v) (inverseQuarterTurn p) := by
  ext t
  change H3CoordinateIdentification.rightFlow v t p∈rotatedSet F ↔ _
  rw [mem_rotatedSet,inverseQuarterTurn_rightFlow]
  rfl

theorem phaseGoodAtTime_rotated (F : Set CoordinatePoint) (v : Horizontal)
    (p : CoordinatePoint) (t : ℝ) :
    H3CoordinateIdentification.phaseGoodAtTime (rotatedSet F) v p t ↔
      H3CoordinateIdentification.phaseGoodAtTime F
        (inverseQuarterHorizontal v) (inverseQuarterTurn p) t := by
  unfold H3CoordinateIdentification.phaseGoodAtTime
  rw [lineCut_rotated]
  simp only [mem_rotatedSet,inverseQuarterTurn_rightFlow]

theorem pointedGood_rotated (F : Set CoordinatePoint) (v : Horizontal) (p : CoordinatePoint) :
    H3CoordinateIdentification.pointedGood (rotatedSet F) v p ↔
      H3CoordinateIdentification.pointedGood F (inverseQuarterHorizontal v) (inverseQuarterTurn p) := by
  simp only [H3CoordinateIdentification.pointedGood,lineCut_rotated,phaseGoodAtTime_rotated]

theorem fourGoodFlags_rotated (F : Set CoordinatePoint) (p : CoordinatePoint) (v w : Horizontal) :
    H3CoordinateIdentification.fourGoodFlags (rotatedSet F) p v w ↔
      H3CoordinateIdentification.fourGoodFlags F
        (inverseQuarterTurn p) (inverseQuarterHorizontal v) (inverseQuarterHorizontal w) := by
  simp only [H3CoordinateIdentification.fourGoodFlags,pointedGood_rotated,inverseQuarterTurn_rightFlow]

theorem ae_fourGoodFlags_rotated (F : Set CoordinatePoint) (hflags : FourFlagsAE F) :
    FourFlagsAE (rotatedSet F) := by
  have hpull := EssentialPhaseTransport.ae_comp_of_measurePreserving
    inverseQuarterTurn_measurePreserving hflags
  filter_upwards [hpull] with p hp
  have hvpull := EssentialPhaseTransport.ae_comp_of_measurePreserving
    inverseQuarterHorizontal_measurePreserving hp
  filter_upwards [hvpull] with v hv
  have hwpull := EssentialPhaseTransport.ae_comp_of_measurePreserving
    inverseQuarterHorizontal_measurePreserving hv
  filter_upwards [hwpull] with w hw
  exact (fourGoodFlags_rotated F p v w).mpr hw

/-- Strong actual horizontal-line conclusion, including zero-X directions.
The two times may have either order; only distinctness and v != 0 are required. -/
theorem boundary_contains_whole_horizontal_flow
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (hflags : FourFlagsAE F) (hflagsC : FourFlagsAE Fᶜ)
    (p : CoordinatePoint) (v : Horizontal) (hv : v≠0)
    (s t : ℝ) (hst : s≠t)
    (hs : H3CoordinateIdentification.rightFlow v s p∈phaseBoundary (volume : Measure CoordinatePoint) F)
    (ht : H3CoordinateIdentification.rightFlow v t p∈phaseBoundary (volume : Measure CoordinatePoint) F) :
    ∀u : ℝ,H3CoordinateIdentification.rightFlow v u p∈phaseBoundary (volume : Measure CoordinatePoint) F := by
  by_cases hvx : v.1≠0
  · exact boundary_contains_flow_of_nonzero_x F hF hflags hflagsC p v hvx s t hst hs ht
  · have hx : v.1=0 := not_ne_iff.mp hvx
    have hy : v.2≠0 := by
      intro hy
      apply hv
      exact Prod.ext hx hy
    have hrotX : (quarterHorizontal v).1≠0 := by
      change -v.2≠0
      exact neg_ne_zero.mpr hy
    have hFr : MeasurableSet (rotatedSet F) := measurableSet_rotatedSet F hF
    have hflagsR : FourFlagsAE (rotatedSet F) := ae_fourGoodFlags_rotated F hflags
    have hflagsRC : FourFlagsAE (rotatedSet F)ᶜ := by
      simpa only [rotatedSet_compl] using ae_fourGoodFlags_rotated Fᶜ hflagsC
    have hsR : H3CoordinateIdentification.rightFlow (quarterHorizontal v) s (quarterTurn p)∈
        phaseBoundary (volume : Measure CoordinatePoint) (rotatedSet F) := by
      simpa only [quarterTurn_rightFlow] using
        (mem_phaseBoundary_rotated F (H3CoordinateIdentification.rightFlow v s p)).mpr hs
    have htR : H3CoordinateIdentification.rightFlow (quarterHorizontal v) t (quarterTurn p)∈
        phaseBoundary (volume : Measure CoordinatePoint) (rotatedSet F) := by
      simpa only [quarterTurn_rightFlow] using
        (mem_phaseBoundary_rotated F (H3CoordinateIdentification.rightFlow v t p)).mpr ht
    have hall := boundary_contains_flow_of_nonzero_x (rotatedSet F) hFr hflagsR hflagsRC
      (quarterTurn p) (quarterHorizontal v) hrotX s t hst hsR htR
    intro u
    apply (mem_phaseBoundary_rotated F (H3CoordinateIdentification.rightFlow v u p)).mp
    simpa only [quarterTurn_rightFlow] using hall u

end
end RicciVerification.H3BoundaryLineRigidity

#print axioms RicciVerification.H3BoundaryLineRigidity.FourFlagsAE
#print axioms RicciVerification.H3BoundaryLineRigidity.boundary_contains_whole_lineData_of_lt
#print axioms RicciVerification.H3BoundaryLineRigidity.boundary_contains_whole_lineData
#print axioms RicciVerification.H3BoundaryLineRigidity.boundary_contains_flow_of_nonzero_x
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterHorizontal
#print axioms RicciVerification.H3BoundaryLineRigidity.inverseQuarterHorizontal
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterTurn
#print axioms RicciVerification.H3BoundaryLineRigidity.inverseQuarterTurn
#print axioms RicciVerification.H3BoundaryLineRigidity.toOldSymmetric
#print axioms RicciVerification.H3BoundaryLineRigidity.fromOldSymmetric
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterHorizontal_inverse
#print axioms RicciVerification.H3BoundaryLineRigidity.inverseQuarterHorizontal_quarter
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterTurn_inverse
#print axioms RicciVerification.H3BoundaryLineRigidity.inverseQuarterTurn_quarter
#print axioms RicciVerification.H3BoundaryLineRigidity.contDiff_quarterTurn
#print axioms RicciVerification.H3BoundaryLineRigidity.contDiff_inverseQuarterTurn
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterTurnHomeomorph
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterHorizontal_measurePreserving
#print axioms RicciVerification.H3BoundaryLineRigidity.inverseQuarterHorizontal_measurePreserving
#print axioms RicciVerification.H3BoundaryLineRigidity.oldVerticalShift_measurePreserving
#print axioms RicciVerification.H3BoundaryLineRigidity.toOldSymmetric_measurePreserving
#print axioms RicciVerification.H3BoundaryLineRigidity.fromOldSymmetric_measurePreserving
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterTurn_eq_shears
#print axioms RicciVerification.H3BoundaryLineRigidity.inverseQuarterTurn_eq_shears
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterTurn_measurePreserving
#print axioms RicciVerification.H3BoundaryLineRigidity.inverseQuarterTurn_measurePreserving
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterTurn_coordinateMul
#print axioms RicciVerification.H3BoundaryLineRigidity.quarterTurn_rightFlow
#print axioms RicciVerification.H3BoundaryLineRigidity.inverseQuarterTurn_rightFlow
#print axioms RicciVerification.H3BoundaryLineRigidity.rotatedSet
#print axioms RicciVerification.H3BoundaryLineRigidity.rotatedSet_eq_preimage
#print axioms RicciVerification.H3BoundaryLineRigidity.rotatedSet_compl
#print axioms RicciVerification.H3BoundaryLineRigidity.measurableSet_rotatedSet
#print axioms RicciVerification.H3BoundaryLineRigidity.mem_rotatedSet
#print axioms RicciVerification.H3BoundaryLineRigidity.phaseInterior_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.mem_phaseInterior_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.mem_phaseSupport_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.mem_phaseBoundary_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.lineCut_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.phaseGoodAtTime_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.pointedGood_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.fourGoodFlags_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.ae_fourGoodFlags_rotated
#print axioms RicciVerification.H3BoundaryLineRigidity.boundary_contains_whole_horizontal_flow
