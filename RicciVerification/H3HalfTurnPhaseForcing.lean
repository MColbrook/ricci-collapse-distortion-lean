module

public import RicciVerification.H3TwoLegPhaseForcing
public import RicciVerification.EssentialPhaseTransport
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Actual H3 half-turn and decreasing-X phase forcing.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these new
bodies and is excluded from independent review. The imported forcing, actual
coordinate/group/flow, phase, support and fixed-pointed-flag suppliers retain
their separately recorded primary/source_inventory/mathematical_review credits.

The actual coordinate map is R((x,y),z)=((-x,-y),z), not full group inversion.
It preserves the nonsymmetric product, sends direction v to -v, and maps the
line (a,b,c) at t to (a,-b,c) at -t. Its homeomorphism and actual product-volume
preservation are constructed. No reflection-MP or reflected-flag premise is
assumed. Phase/support/boundary transport follows from the actual MP homeomorph.
Nested AE flag and restricted line-mass transport are derived before invoking
the already defined positive-X forcing result.

The resulting decreasing-X theorem retains the two actual orders:
same support: q0 < z < mid < p; opposite support: mid < z < q0 < p.
The second case is still BACKTRACKING. This module does not claim whole-line
boundary rigidity, zero-X line coverage, ordinary coordinate convexity,
classification or Naor--Young; those applications remain separate.

Canonical real Haar-negation invariance, product MP, measurable equivalences,
homeomorphisms, AE/restriction transport and set algebra retain the pinned
Mathlib Apache 2.0 notices, including Yury Kudryashov, Floris van Doorn,
Johannes Hoelzl, Mario Carneiro and the original contributors. The imported
essential-phase transport retains Source's explicit provenance. Only ordinary
product-coordinate measures/topologies are used; no raw H3 instance is added.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace RicciVerification.H3HalfTurnPhaseForcing
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart EssentialPhase
open H3IncidencePhaseRectangles H3TwoLegPhaseForcing

def timeNeg : ℝ≃ᵐℝ where
  toEquiv := {
    toFun := fun t => -t
    invFun := fun t => -t
    left_inv := neg_neg
    right_inv := neg_neg }
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

def halfTurn (p : CoordinatePoint) : CoordinatePoint := ((-p.1.1,-p.1.2),p.2)

def lineTurn (l : LineData) : LineData := (l.1,(-l.2.1,l.2.2))

def pointHalfTurn (p : HeisenbergPoint 1) : HeisenbergPoint 1 :=
  ⟨fun j => -p.x j,fun j => -p.y j,p.z⟩

def reflectedSet (F : Set CoordinatePoint) : Set CoordinatePoint := halfTurn ⁻¹' F

def reflectedLines (W : Set LineData) : Set LineData := lineTurn ⁻¹' W

def decreasingReferenceOrder (backtrack : Bool) (p mid z lo hi : ℝ) : Prop :=
  lo<hi ∧ if backtrack then mid<z ∧ z<lo ∧ hi<p
    else hi<z ∧ z<mid ∧ mid<p

theorem halfTurn_involutive (p : CoordinatePoint) : halfTurn (halfTurn p)=p := by
  ext <;> simp [halfTurn]

theorem lineTurn_involutive (l : LineData) : lineTurn (lineTurn l)=l := by
  ext <;> simp [lineTurn]

theorem contDiff_halfTurn : ContDiff ℝ ⊤ halfTurn := by
  unfold halfTurn
  fun_prop

theorem contDiff_lineTurn : ContDiff ℝ ⊤ lineTurn := by
  unfold lineTurn
  fun_prop

def halfTurnHomeomorph : CoordinatePoint≃ₜCoordinatePoint where
  toFun := halfTurn
  invFun := halfTurn
  left_inv := halfTurn_involutive
  right_inv := halfTurn_involutive
  continuous_toFun := contDiff_halfTurn.continuous
  continuous_invFun := contDiff_halfTurn.continuous

def lineTurnHomeomorph : LineData≃ₜLineData where
  toFun := lineTurn
  invFun := lineTurn
  left_inv := lineTurn_involutive
  right_inv := lineTurn_involutive
  continuous_toFun := contDiff_lineTurn.continuous
  continuous_invFun := contDiff_lineTurn.continuous

theorem timeNeg_measurePreserving :
    MeasurePreserving timeNeg (volume : Measure ℝ) (volume : Measure ℝ) :=
  measurePreserving_neg (volume : Measure ℝ)

theorem negHorizontal_measurePreserving :
    MeasurePreserving (fun v : Horizontal => -v)
      (volume : Measure Horizontal) (volume : Measure Horizontal) := by
  change MeasurePreserving (Prod.map timeNeg timeNeg) volume volume
  exact timeNeg_measurePreserving.prod timeNeg_measurePreserving

theorem halfTurn_measurePreserving :
    MeasurePreserving halfTurn (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) := by
  change MeasurePreserving (Prod.map (Prod.map timeNeg timeNeg) id) volume volume
  exact (timeNeg_measurePreserving.prod timeNeg_measurePreserving).prod
    (MeasurePreserving.id (volume : Measure ℝ))

theorem lineTurn_measurePreserving :
    MeasurePreserving lineTurn (volume : Measure LineData) (volume : Measure LineData) := by
  change MeasurePreserving (Prod.map id (Prod.map timeNeg id)) volume volume
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    (timeNeg_measurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ)))

theorem halfTurn_coordinateMul (p q : CoordinatePoint) :
    halfTurn (coordinateMul p q)=coordinateMul (halfTurn p) (halfTurn q) := by
  ext <;> dsimp only [halfTurn,coordinateMul] <;> ring

theorem pointCoordinates_pointHalfTurn (p : HeisenbergPoint 1) :
    pointCoordinates (pointHalfTurn p)=halfTurn (pointCoordinates p) := rfl

theorem pointHalfTurn_mul (p q : HeisenbergPoint 1) :
    pointHalfTurn (heisenbergMul p q)=heisenbergMul (pointHalfTurn p) (pointHalfTurn q) := by
  apply pointCoordinates.injective
  simp only [pointCoordinates_pointHalfTurn,pointCoordinates_mul,halfTurn_coordinateMul]

theorem halfTurn_coordinateExp (v : Horizontal) :
    halfTurn (coordinateExp v)=coordinateExp (-v) := by
  ext <;> dsimp only [halfTurn,coordinateExp,Prod.fst_neg,Prod.snd_neg] <;> ring

theorem halfTurn_rightFlow (v : Horizontal) (t : ℝ) (p : CoordinatePoint) :
    halfTurn (H3CoordinateIdentification.rightFlow v t p)=
      H3CoordinateIdentification.rightFlow (-v) t (halfTurn p) := by
  ext <;> simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,halfTurn,Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,
    smul_eq_mul] <;> ring

theorem halfTurn_linePoint (l : LineData) (t : ℝ) :
    halfTurn (linePoint l t)=linePoint (lineTurn l) (-t) := by
  ext <;> dsimp only [halfTurn,linePoint,lineTurn] <;> ring

theorem lineParameters_halfTurn (p : CoordinatePoint) (v : Horizontal) :
    H3PointDirectionLineCoordinates.lineParameters (halfTurn p) (-v)=
      lineTurn (H3PointDirectionLineCoordinates.lineParameters p v) := by
  by_cases hv : v.1=0
  · ext <;> simp [H3PointDirectionLineCoordinates.lineParameters,halfTurn,lineTurn,hv] <;> ring
  · ext <;> dsimp only [H3PointDirectionLineCoordinates.lineParameters,halfTurn,lineTurn,
      Prod.fst_neg,Prod.snd_neg] <;> field_simp [hv] <;> ring

theorem reflectedSet_compl (F : Set CoordinatePoint) :
    reflectedSet Fᶜ=(reflectedSet F)ᶜ := rfl

theorem reflectedSet_eq_image (F : Set CoordinatePoint) :
    reflectedSet F=halfTurnHomeomorph '' F := by
  ext p
  constructor
  · intro hp
    exact ⟨halfTurn p,hp,halfTurn_involutive p⟩
  · rintro ⟨p,hp,rfl⟩
    change halfTurn (halfTurn p)∈F
    rw [halfTurn_involutive]
    exact hp

theorem measurableSet_reflectedSet (F : Set CoordinatePoint) (hF : MeasurableSet F) :
    MeasurableSet (reflectedSet F) :=
  hF.preimage contDiff_halfTurn.continuous.measurable

theorem reflectedLines_isOpen (W : Set LineData) (hW : IsOpen W) : IsOpen (reflectedLines W) :=
  hW.preimage contDiff_lineTurn.continuous

theorem lineTurn_mem_reflectedLines (W : Set LineData) (l : LineData) :
    lineTurn l∈reflectedLines W ↔ l∈W := by
  change lineTurn (lineTurn l)∈W ↔ l∈W
  rw [lineTurn_involutive]

theorem phaseInterior_reflected (F : Set CoordinatePoint) :
    phaseInterior (volume : Measure CoordinatePoint) (reflectedSet F)=
      reflectedSet (phaseInterior (volume : Measure CoordinatePoint) F) := by
  have h := EssentialPhaseTransport.phaseInterior_image halfTurnHomeomorph volume volume
    halfTurn_measurePreserving halfTurn_measurePreserving F
  rw [←reflectedSet_eq_image,←reflectedSet_eq_image] at h
  exact h

theorem support_eq_compl_phaseInterior_compl (F : Set CoordinatePoint) :
    phaseSupport (volume : Measure CoordinatePoint) F=
      (phaseInterior (volume : Measure CoordinatePoint) Fᶜ)ᶜ := by
  simp only [phaseInterior,compl_compl]

theorem phaseSupport_reflected (F : Set CoordinatePoint) :
    phaseSupport (volume : Measure CoordinatePoint) (reflectedSet F)=
      reflectedSet (phaseSupport (volume : Measure CoordinatePoint) F) := by
  calc
    _ = (phaseInterior (volume : Measure CoordinatePoint) (reflectedSet F)ᶜ)ᶜ :=
      support_eq_compl_phaseInterior_compl (reflectedSet F)
    _ = (phaseInterior (volume : Measure CoordinatePoint) (reflectedSet Fᶜ))ᶜ := by
      rw [reflectedSet_compl]
    _ = (reflectedSet (phaseInterior (volume : Measure CoordinatePoint) Fᶜ))ᶜ := by
      rw [phaseInterior_reflected]
    _ = reflectedSet ((phaseInterior (volume : Measure CoordinatePoint) Fᶜ)ᶜ) :=
      (reflectedSet_compl _).symm
    _ = _ := by rw [←support_eq_compl_phaseInterior_compl]

theorem phaseBoundary_reflected (F : Set CoordinatePoint) :
    phaseBoundary (volume : Measure CoordinatePoint) (reflectedSet F)=
      reflectedSet (phaseBoundary (volume : Measure CoordinatePoint) F) := by
  unfold phaseBoundary
  rw [←reflectedSet_compl,phaseSupport_reflected,phaseSupport_reflected]
  rfl

theorem mem_phaseInterior_reflected (F : Set CoordinatePoint) (p : CoordinatePoint) :
    halfTurn p∈phaseInterior (volume : Measure CoordinatePoint) (reflectedSet F) ↔
      p∈phaseInterior (volume : Measure CoordinatePoint) F := by
  rw [phaseInterior_reflected]
  change halfTurn (halfTurn p)∈phaseInterior (volume : Measure CoordinatePoint) F ↔ _
  rw [halfTurn_involutive]

theorem mem_phaseSupport_reflected (F : Set CoordinatePoint) (p : CoordinatePoint) :
    halfTurn p∈phaseSupport (volume : Measure CoordinatePoint) (reflectedSet F) ↔
      p∈phaseSupport (volume : Measure CoordinatePoint) F := by
  rw [phaseSupport_reflected]
  change halfTurn (halfTurn p)∈phaseSupport (volume : Measure CoordinatePoint) F ↔ _
  rw [halfTurn_involutive]

theorem mem_phaseBoundary_reflected (F : Set CoordinatePoint) (p : CoordinatePoint) :
    halfTurn p∈phaseBoundary (volume : Measure CoordinatePoint) (reflectedSet F) ↔
      p∈phaseBoundary (volume : Measure CoordinatePoint) F := by
  rw [phaseBoundary_reflected]
  change halfTurn (halfTurn p)∈phaseBoundary (volume : Measure CoordinatePoint) F ↔ _
  rw [halfTurn_involutive]

theorem sourcePhase_reflected (F : Set CoordinatePoint) (b : Bool) :
    sourcePhase (reflectedSet F) b=reflectedSet (sourcePhase F b) := by
  cases b <;> rfl

theorem lineCut_reflected (F : Set CoordinatePoint) (v : Horizontal) (p : CoordinatePoint) :
    H3CoordinateIdentification.lineCut (reflectedSet F) v p=
      H3CoordinateIdentification.lineCut F (-v) (halfTurn p) := by
  ext t
  change halfTurn (H3CoordinateIdentification.rightFlow v t p)∈F ↔
    H3CoordinateIdentification.rightFlow (-v) t (halfTurn p)∈F
  rw [halfTurn_rightFlow]

theorem phaseGoodAtTime_reflected (F : Set CoordinatePoint) (v : Horizontal)
    (p : CoordinatePoint) (t : ℝ) :
    H3CoordinateIdentification.phaseGoodAtTime (reflectedSet F) v p t ↔
      H3CoordinateIdentification.phaseGoodAtTime F (-v) (halfTurn p) t := by
  unfold H3CoordinateIdentification.phaseGoodAtTime
  rw [lineCut_reflected]
  change
    ((halfTurn (H3CoordinateIdentification.rightFlow v t p)∈F ∧
        t∈phaseInterior (volume : Measure ℝ) (H3CoordinateIdentification.lineCut F (-v) (halfTurn p))) ∨
      (halfTurn (H3CoordinateIdentification.rightFlow v t p)∉F ∧
        t∈phaseInterior (volume : Measure ℝ) (H3CoordinateIdentification.lineCut F (-v) (halfTurn p))ᶜ)) ↔ _
  rw [halfTurn_rightFlow]

theorem pointedGood_reflected (F : Set CoordinatePoint) (v : Horizontal) (p : CoordinatePoint) :
    H3CoordinateIdentification.pointedGood (reflectedSet F) v p ↔
      H3CoordinateIdentification.pointedGood F (-v) (halfTurn p) := by
  simp only [H3CoordinateIdentification.pointedGood,lineCut_reflected,phaseGoodAtTime_reflected]

theorem fourGoodFlags_reflected (F : Set CoordinatePoint) (p : CoordinatePoint)
    (v w : Horizontal) :
    H3CoordinateIdentification.fourGoodFlags (reflectedSet F) p v w ↔
      H3CoordinateIdentification.fourGoodFlags F (halfTurn p) (-v) (-w) := by
  simp only [H3CoordinateIdentification.fourGoodFlags,pointedGood_reflected,halfTurn_rightFlow]

theorem ae_pointedGood_reflected_of_fixed_pointedGood (F : Set CoordinatePoint)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood F v p) :
    ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood (reflectedSet F) v p := by
  intro v
  have h := EssentialPhaseTransport.ae_comp_of_measurePreserving halfTurn_measurePreserving (hpg (-v))
  filter_upwards [h] with p hp
  exact (pointedGood_reflected F v p).mpr hp

theorem ae_fourGoodFlags_reflected (F : Set CoordinatePoint)
    (hflags : ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F p v w) :
    ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,
        H3CoordinateIdentification.fourGoodFlags (reflectedSet F) p v w := by
  have hpull := EssentialPhaseTransport.ae_comp_of_measurePreserving halfTurn_measurePreserving hflags
  filter_upwards [hpull] with p hp
  have hvpull := EssentialPhaseTransport.ae_comp_of_measurePreserving negHorizontal_measurePreserving hp
  filter_upwards [hvpull] with v hv
  have hwpull := EssentialPhaseTransport.ae_comp_of_measurePreserving negHorizontal_measurePreserving hv
  filter_upwards [hwpull] with w hw
  exact (fourGoodFlags_reflected F p v w).mpr hw

theorem outerCut_reflected (F : Set CoordinatePoint) (l : LineData) :
    outerCut (reflectedSet F) l=timeNeg ⁻¹' outerCut F (lineTurn l) := by
  ext t
  change halfTurn (linePoint l t)∈F ↔ linePoint (lineTurn l) (-t)∈F
  rw [halfTurn_linePoint]

theorem lineMass_reflected (F : Set CoordinatePoint) (l : LineData) :
    H3TwoLegLineMassTransfer.lineMass (reflectedSet F) l=
      H3TwoLegLineMassTransfer.lineMass F (lineTurn l) := by
  change (volume : Measure ℝ) (outerCut (reflectedSet F) l)=
    (volume : Measure ℝ) (outerCut F (lineTurn l))
  rw [outerCut_reflected]
  exact timeNeg_measurePreserving.measure_preimage_equiv _

theorem witnessMass_reflected (F : Set CoordinatePoint) (lo hi : ℝ) (l : LineData) :
    witnessMass (reflectedSet F) lo hi l=witnessMass F (-hi) (-lo) (lineTurn l) := by
  have he : Ioo lo hi∩outerCut (reflectedSet F) l=
      timeNeg ⁻¹' (Ioo (-hi) (-lo)∩outerCut F (lineTurn l)) := by
    ext t
    change ((lo<t ∧ t<hi) ∧ halfTurn (linePoint l t)∈F) ↔
      ((-hi< -t ∧ -t< -lo) ∧ linePoint (lineTurn l) (-t)∈F)
    rw [halfTurn_linePoint]
    simp only [neg_lt_neg_iff]
    tauto
  unfold witnessMass
  rw [he]
  exact timeNeg_measurePreserving.measure_preimage_equiv _

theorem ae_reflected_witnessMass (F : Set CoordinatePoint) (W : Set LineData)
    (hW : MeasurableSet W) (lo hi : ℝ)
    (hline : ∀ᵐ l : LineData ∂(volume : Measure LineData).restrict W,
      0<witnessMass F lo hi l) :
    ∀ᵐ l : LineData ∂(volume : Measure LineData).restrict (reflectedLines W),
      0<witnessMass (reflectedSet F) (-hi) (-lo) l := by
  have hraw := (ae_restrict_iff' hW).mp hline
  have hpull := EssentialPhaseTransport.ae_comp_of_measurePreserving lineTurn_measurePreserving hraw
  have hWR : MeasurableSet (reflectedLines W) :=
    hW.preimage contDiff_lineTurn.continuous.measurable
  apply (ae_restrict_iff' hWR).mpr
  filter_upwards [hpull] with l hl
  intro hlW
  change lineTurn l∈W at hlW
  rw [witnessMass_reflected]
  simpa only [neg_neg] using hl hlW

theorem decreasingReferenceOrder_reflected (backtrack : Bool) (p mid z lo hi : ℝ)
    (h : decreasingReferenceOrder backtrack p mid z lo hi) :
    referenceOrder backtrack (-p) (-mid) (-z) (-hi) (-lo) := by
  cases backtrack
  · change lo<hi ∧ hi<z ∧ z<mid ∧ mid<p at h
    change -hi< -lo ∧ -p< -mid ∧ -mid< -z ∧ -z< -hi
    exact ⟨by linarith only [h.1],by linarith only [h.2.2.2],
      by linarith only [h.2.2.1],by linarith only [h.2.1]⟩
  · change lo<hi ∧ mid<z ∧ z<lo ∧ hi<p at h
    change -hi< -lo ∧ -p< -hi ∧ -lo< -z ∧ -z< -mid
    exact ⟨by linarith only [h.1],by linarith only [h.2.2.2],
      by linarith only [h.2.2.1],by linarith only [h.2.1]⟩

/-- Decreasing-X forcing is DERIVED through the actual half-turn. Its inputs
are solely the ORIGINAL support, nearby-line mass and four-flag suppliers. -/
theorem decreasing_reference_endpoint_phase_of_nearby_line_mass
    (F : Set CoordinatePoint) (hF : MeasurableSet F) (backtrack : Bool)
    (W : Set LineData) (hW : IsOpen W) (l : LineData) (hl : l∈W)
    (p mid z lo hi : ℝ) (horder : decreasingReferenceOrder backtrack p mid z lo hi)
    (hp : linePoint l p∈phaseSupport (volume : Measure CoordinatePoint)
      (sourcePhase F backtrack))
    (hline : ∀ᵐ k : LineData ∂(volume : Measure LineData).restrict W,
      0<witnessMass F lo hi k)
    (hflags : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w) :
    linePoint l z∈phaseInterior (volume : Measure CoordinatePoint) F := by
  have hF' : MeasurableSet (reflectedSet F) := measurableSet_reflectedSet F hF
  have hW' : IsOpen (reflectedLines W) := reflectedLines_isOpen W hW
  have hl' : lineTurn l∈reflectedLines W := (lineTurn_mem_reflectedLines W l).mpr hl
  have horder' := decreasingReferenceOrder_reflected backtrack p mid z lo hi horder
  have hp' : linePoint (lineTurn l) (-p)∈phaseSupport (volume : Measure CoordinatePoint)
      (sourcePhase (reflectedSet F) backtrack) := by
    rw [←halfTurn_linePoint,sourcePhase_reflected]
    exact (mem_phaseSupport_reflected (sourcePhase F backtrack) (linePoint l p)).mpr hp
  have hline' := ae_reflected_witnessMass F W hW.measurableSet lo hi hline
  have hflags' := ae_fourGoodFlags_reflected F hflags
  have hphase := reference_endpoint_phase_of_nearby_line_mass (reflectedSet F) hF' backtrack
    (reflectedLines W) hW' (lineTurn l) hl' (-p) (-mid) (-z) (-hi) (-lo)
      horder' hp' hline' hflags'
  apply (mem_phaseInterior_reflected F (linePoint l z)).mp
  simpa only [halfTurn_linePoint] using hphase

end
end RicciVerification.H3HalfTurnPhaseForcing

#print axioms RicciVerification.H3HalfTurnPhaseForcing.timeNeg
#print axioms RicciVerification.H3HalfTurnPhaseForcing.halfTurn
#print axioms RicciVerification.H3HalfTurnPhaseForcing.lineTurn
#print axioms RicciVerification.H3HalfTurnPhaseForcing.pointHalfTurn
#print axioms RicciVerification.H3HalfTurnPhaseForcing.reflectedSet
#print axioms RicciVerification.H3HalfTurnPhaseForcing.reflectedLines
#print axioms RicciVerification.H3HalfTurnPhaseForcing.decreasingReferenceOrder
#print axioms RicciVerification.H3HalfTurnPhaseForcing.halfTurn_involutive
#print axioms RicciVerification.H3HalfTurnPhaseForcing.lineTurn_involutive
#print axioms RicciVerification.H3HalfTurnPhaseForcing.contDiff_halfTurn
#print axioms RicciVerification.H3HalfTurnPhaseForcing.contDiff_lineTurn
#print axioms RicciVerification.H3HalfTurnPhaseForcing.halfTurnHomeomorph
#print axioms RicciVerification.H3HalfTurnPhaseForcing.lineTurnHomeomorph
#print axioms RicciVerification.H3HalfTurnPhaseForcing.timeNeg_measurePreserving
#print axioms RicciVerification.H3HalfTurnPhaseForcing.negHorizontal_measurePreserving
#print axioms RicciVerification.H3HalfTurnPhaseForcing.halfTurn_measurePreserving
#print axioms RicciVerification.H3HalfTurnPhaseForcing.lineTurn_measurePreserving
#print axioms RicciVerification.H3HalfTurnPhaseForcing.halfTurn_coordinateMul
#print axioms RicciVerification.H3HalfTurnPhaseForcing.pointCoordinates_pointHalfTurn
#print axioms RicciVerification.H3HalfTurnPhaseForcing.pointHalfTurn_mul
#print axioms RicciVerification.H3HalfTurnPhaseForcing.halfTurn_coordinateExp
#print axioms RicciVerification.H3HalfTurnPhaseForcing.halfTurn_rightFlow
#print axioms RicciVerification.H3HalfTurnPhaseForcing.halfTurn_linePoint
#print axioms RicciVerification.H3HalfTurnPhaseForcing.lineParameters_halfTurn
#print axioms RicciVerification.H3HalfTurnPhaseForcing.reflectedSet_compl
#print axioms RicciVerification.H3HalfTurnPhaseForcing.reflectedSet_eq_image
#print axioms RicciVerification.H3HalfTurnPhaseForcing.measurableSet_reflectedSet
#print axioms RicciVerification.H3HalfTurnPhaseForcing.reflectedLines_isOpen
#print axioms RicciVerification.H3HalfTurnPhaseForcing.lineTurn_mem_reflectedLines
#print axioms RicciVerification.H3HalfTurnPhaseForcing.phaseInterior_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.support_eq_compl_phaseInterior_compl
#print axioms RicciVerification.H3HalfTurnPhaseForcing.phaseSupport_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.phaseBoundary_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.mem_phaseInterior_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.mem_phaseSupport_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.mem_phaseBoundary_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.sourcePhase_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.lineCut_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.phaseGoodAtTime_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.pointedGood_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.fourGoodFlags_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.ae_pointedGood_reflected_of_fixed_pointedGood
#print axioms RicciVerification.H3HalfTurnPhaseForcing.ae_fourGoodFlags_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.outerCut_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.lineMass_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.witnessMass_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.ae_reflected_witnessMass
#print axioms RicciVerification.H3HalfTurnPhaseForcing.decreasingReferenceOrder_reflected
#print axioms RicciVerification.H3HalfTurnPhaseForcing.decreasing_reference_endpoint_phase_of_nearby_line_mass