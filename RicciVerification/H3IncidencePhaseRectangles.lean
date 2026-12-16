module

public import RicciVerification.H3HorizontalIncidenceNullTransfer
public import RicciVerification.H3IncidenceRuledSurface
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Rational phase rectangles for actual horizontal-incidence bridges.

This is an authorized exclusive draft authored by the source_inventory AI.
The author participated in earlier strategy/source reviews and authored the
imported real no-alternation, phase-transport and pointed-flag suppliers.
Accordingly the author is excluded from independent reviews of this module.
No Lean, native checks, SSH, native logs or Comparator were run by the author.

The primary-authored incidence chart/null-transfer modules supply actual
nondegenerate line pairs and FOUR actual pointed flags. The mathematical_review
AI authored the separately credited ruled-surface geometry used here as phi.
All of these owned suppliers retain their own authorship and review exclusions.
Canonical product/AE/Fubini results retain Floris van Doorn's and the original
measure contributors' pinned Apache 2.0 notices; real translations, rational
density, order intervals and convexity retain their original Mathlib notices.
The countable rational-window construction is motivated by the corrected
Cheeger--Kleiner arXiv:0907.3295v2 horizontal-incidence argument.

Only RELATIVE real-line essential phases are used to choose the rectangle.
No ambient phase coverage, ordinary coordinate convexity, Lusin
parameterization, or fixed-point pullback of an ambient null set is assumed.
For equal endpoint phase signs the bridge window is (1/4,3/4); for different
signs it is (-3/4,-1/4). Thus both windows avoid 0 and 1 and are valid for the
actual ruled-surface strict-submersion supplier. The nonempty rational outer
interval has nonzero incidence denominator at EVERY time, not just almost
every time. Both original outer cuts are proved AE empty/full/open rays.

This is a phase-window supplier. It does not construct the remaining
surface/line intersection charts, apply SurfaceLineMassTransfer, prove ambient
phase coverage/convexity, classify H3 monotone sets, or prove Naor--Young.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false

namespace RicciVerification.H3IncidencePhaseRectangles
open Set MeasureTheory Filter Topology
open H3TwoLeg H3HorizontalIncidenceChart H3IncidenceRuledSurface
open EssentialPhase
attribute [local instance] Classical.propDecidable

/-- True chooses the cut, false its complement. -/
def phasePick {X : Type*} (C : Set X) (b : Bool) : Set X :=
  if b then C else Cᶜ

/-- Actual membership and the matching RELATIVE essential phase at a real time. -/
def linePhaseFlag (C : Set ℝ) (t : ℝ) : Prop :=
  (t∈C ∧ t∈phaseInterior (volume : Measure ℝ) C) ∨
    (t∉C ∧ t∈phaseInterior (volume : Measure ℝ) Cᶜ)

theorem linePhaseFlag_exists_phase {C : Set ℝ} {t : ℝ}
    (h : linePhaseFlag C t) :
    ∃b : Bool,t∈phaseInterior (volume : Measure ℝ) (phasePick C b) := by
  rcases h with h | h
  · exact ⟨true,by simpa only [phasePick,ite_true] using h.2⟩
  · exact ⟨false,by simpa only [phasePick,Bool.false_eq_true,ite_false] using h.2⟩

theorem linePhaseFlag_select {C : Set ℝ} {t : ℝ} (b : Bool)
    (h : linePhaseFlag C t) (hm : t∈C ↔ b=true) :
    t∈phaseInterior (volume : Measure ℝ) (phasePick C b) := by
  cases b
  · have hn : t∉C := by simpa only [Bool.false_eq_true,iff_false] using hm
    rcases h with h | h
    · exact (hn h.1).elim
    · simpa only [phasePick,Bool.false_eq_true,ite_false] using h.2
  · have hy : t∈C := hm.mpr rfl
    rcases h with h | h
    · simpa only [phasePick,ite_true] using h.2
    · exact (h.1 hy).elim

/-- Matching relative phases force the membership sign only at an actual flag. -/
theorem linePhaseFlag_mem_iff {C : Set ℝ} (hC : MeasurableSet C) {t : ℝ}
    (b : Bool) (h : linePhaseFlag C t)
    (hb : t∈phaseInterior (volume : Measure ℝ) (phasePick C b)) :
    t∈C ↔ b=true := by
  have hd := Set.disjoint_left.mp
    (phaseInteriors_disjoint_of_isOpenPosMeasure (volume : Measure ℝ) C hC)
  cases b
  · have hb' : t∈phaseInterior (volume : Measure ℝ) Cᶜ := by
      simpa only [phasePick,Bool.false_eq_true,ite_false] using hb
    have hn : t∉C := by
      intro ht
      rcases h with hp | hn
      · exact hd hp.2 hb'
      · exact hn.1 ht
    simpa only [Bool.false_eq_true,iff_false] using hn
  · have hb' : t∈phaseInterior (volume : Measure ℝ) C := by
      simpa only [phasePick,ite_true] using hb
    have hy : t∈C := by
      rcases h with hp | hn
      · exact hp.1
      · exact (hd hb' hn.2).elim
    simpa only [iff_true] using hy

/-- Deterministic interpolation: the flag is needed only at the middle point. -/
theorem linePhaseFlag_between_same_phase (C : Set ℝ) (hC : MeasurableSet C)
    (hm : RealAENoAlternation.AENoAlternation C) (a b c : ℝ)
    (hab : a≤b) (hbc : b≤c)
    (ha : a∈phaseInterior (volume : Measure ℝ) C)
    (hc : c∈phaseInterior (volume : Measure ℝ) C)
    (hb : linePhaseFlag C b) : b∈C := by
  have hconv := convex_iff_ordConnected.mp
    (RealAENoAlternation.phaseInterior_convex C hC hm)
  have hphase : b∈phaseInterior (volume : Measure ℝ) C :=
    hconv.out ha hc ⟨hab,hbc⟩
  exact (linePhaseFlag_mem_iff hC true hb
    (by simpa only [phasePick,ite_true] using hphase)).mpr rfl

/-- Deterministic extrapolation after an opposite phase: a<b<c. -/
theorem linePhaseFlag_after_opposite_phase (C : Set ℝ) (hC : MeasurableSet C)
    (hm : RealAENoAlternation.AENoAlternation C) (a b c : ℝ)
    (hab : a<b) (hbc : b<c)
    (ha : a∈phaseInterior (volume : Measure ℝ) Cᶜ)
    (hb : b∈phaseInterior (volume : Measure ℝ) C)
    (hc : linePhaseFlag C c) : c∈C := by
  have hconv := convex_iff_ordConnected.mp
    (RealAENoAlternation.phaseInterior_convex Cᶜ hC.compl
      (RealAENoAlternation.aeNoAlternation_compl hm))
  have hd := Set.disjoint_left.mp
    (phaseInteriors_disjoint_of_isOpenPosMeasure (volume : Measure ℝ) C hC)
  by_contra hn
  rcases hc with hp | hp
  · exact hn hp.1
  · have hbad : b∈phaseInterior (volume : Measure ℝ) Cᶜ :=
      hconv.out ha hp.2 ⟨hab.le,hbc.le⟩
    exact hd hb hbad

/-- This includes the two constant possibilities, as required by AE monotonicity. -/
def IsAERay (C : Set ℝ) : Prop :=
  C =ᵐ[volume] (∅ : Set ℝ) ∨ C =ᵐ[volume] (univ : Set ℝ) ∨
    ∃a : ℝ,C =ᵐ[volume] Iio a ∨ C =ᵐ[volume] Ioi a

/-- Real translation transports the genuine product-measure triple condition. -/
theorem aeNoAlternation_of_shift (C : Set ℝ) (s : ℝ)
    (h : RealAENoAlternation.AENoAlternation {u : ℝ | u+s∈C}) :
    RealAENoAlternation.AENoAlternation C := by
  have ht : MeasurePreserving (fun u : ℝ => u+ -s)
      (volume : Measure ℝ) (volume : Measure ℝ) :=
    measurePreserving_add_right (volume : Measure ℝ) (-s)
  have hp : MeasurePreserving
      (Prod.map (fun u : ℝ => u+ -s)
        (Prod.map (fun u : ℝ => u+ -s) (fun u : ℝ => u+ -s)))
      (volume : Measure (ℝ×(ℝ×ℝ))) (volume : Measure (ℝ×(ℝ×ℝ))) :=
    ht.prod (ht.prod ht)
  unfold RealAENoAlternation.AENoAlternation at h ⊢
  have ha := EssentialPhaseTransport.ae_comp_of_measurePreserving hp h
  filter_upwards [ha] with q hq
  rcases q with ⟨a,b,c⟩
  simp only [Prod.map_apply,Set.mem_ofPred_eq] at hq
  intro h01 h12
  have h01' : a+ -s<b+ -s := by linarith only [h01]
  have h12' : b+ -s<c+ -s := by linarith only [h12]
  have hh := hq h01' h12'
  simpa only [Set.mem_ofPred_eq,add_assoc,neg_add_cancel,add_zero] using hh

def outerCut (E : Set CoordinatePoint) (l : LineData) : Set ℝ :=
  {t | linePoint l t∈E}

theorem rightFlow_linePoint (l : LineData) (t u : ℝ) :
    H3CoordinateIdentification.rightFlow ((1 : ℝ),l.1) u (linePoint l t)=
      linePoint l (t+u) := by
  simp only [H3CoordinateIdentification.rightFlow,H3TwoLeg.pointCoordinates_horizontalExp]
  ext <;> simp [coordinateMul,linePoint,smul_eq_mul] <;> ring

theorem lineCut_linePoint (E : Set CoordinatePoint) (l : LineData) (t : ℝ) :
    H3CoordinateIdentification.lineCut E ((1 : ℝ),l.1) (linePoint l t)=
      {u : ℝ | u+t∈outerCut E l} := by
  ext u
  change H3CoordinateIdentification.rightFlow ((1 : ℝ),l.1) u (linePoint l t)∈E ↔
    linePoint l (u+t)∈E
  rw [rightFlow_linePoint,add_comm t u]

theorem measurableSet_outerCut (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (l : LineData) : MeasurableSet (outerCut E l) := by
  have hc : Continuous (fun t : ℝ => linePoint l t) := by
    unfold linePoint
    fun_prop
  exact hE.preimage hc.measurable

/-- Reuse of the proved generic reanchoring through the actual H3 identification. -/
theorem old_phaseGoodAtTime_reanchor (E : Set CoordinatePoint) (v : Horizontal)
    (p : CoordinatePoint) (t : ℝ) :
    H3CoordinateIdentification.phaseGoodAtTime E v p t ↔
      H3CoordinateIdentification.phaseGoodAtTime E v
        (H3CoordinateIdentification.rightFlow v t p) 0 := by
  have h := HeisenbergPointedLineGoodFlags.phaseGoodAtTime_reanchor
    (H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E)
    (H3CoordinateIdentification.horizontalLinearEquiv.symm v)
    (H3CoordinateIdentification.coordinateLinearEquiv.symm p) t
  rw [H3CoordinateIdentification.phaseGoodAtTime_identification,
    H3CoordinateIdentification.phaseGoodAtTime_identification] at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply,
    H3CoordinateIdentification.coordinateRightFlow_symm_identification] using h

theorem outerFlag_of_pointed (E : Set CoordinatePoint) (l : LineData) (t : ℝ)
    (h : H3CoordinateIdentification.pointedGood E ((1 : ℝ),l.1) (linePoint l t)) :
    linePhaseFlag (outerCut E l) t := by
  have ht : H3CoordinateIdentification.phaseGoodAtTime E ((1 : ℝ),l.1)
      (linePoint l 0) t := by
    apply (old_phaseGoodAtTime_reanchor E ((1 : ℝ),l.1) (linePoint l 0) t).mpr
    simpa only [rightFlow_linePoint,zero_add] using h.2
  change linePhaseFlag
    (H3CoordinateIdentification.lineCut E ((1 : ℝ),l.1) (linePoint l 0)) t at ht
  have hset : H3CoordinateIdentification.lineCut E ((1 : ℝ),l.1) (linePoint l 0)=
      outerCut E l := by
    convert lineCut_linePoint E l 0 using 1 <;>
      ext u <;> simp only [Set.mem_ofPred_eq,add_zero]
  simpa only [hset] using ht

theorem outerCut_ae_ray_of_pointed (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (l : LineData) (t : ℝ)
    (h : H3CoordinateIdentification.pointedGood E ((1 : ℝ),l.1) (linePoint l t)) :
    IsAERay (outerCut E l) := by
  have hm := h.1
  rw [lineCut_linePoint] at hm
  exact RealAENoAlternation.ae_empty_univ_or_open_ray (outerCut E l)
    (measurableSet_outerCut E hE l) (aeNoAlternation_of_shift (outerCut E l) t hm)

def bridgeCut (E : Set CoordinatePoint) (pair : LineData×LineData) (t : ℝ) : Set ℝ :=
  {lambda | phi pair t lambda∈E}

theorem phi_eq_rightFlow (pair : LineData×LineData) (t lambda : ℝ) :
    phi pair t lambda=H3CoordinateIdentification.rightFlow (forward (pair,t)).2
      lambda (forward (pair,t)).1.1 := by
  unfold phi H3CoordinateIdentification.rightFlow
  rw [H3TwoLeg.pointCoordinates_horizontalExp]
  rfl

/-- Division is only used as a Borel map here; no global continuity is asserted. -/
theorem measurable_phi (pair : LineData×LineData) :
    Measurable (fun z : ℝ×ℝ => phi pair z.1 z.2) := by
  have hm : Measurable (fun z : ℝ×ℝ =>
      (((forward (pair,z.1)).2,z.2),(forward (pair,z.1)).1.1)) := by
    unfold forward secondParameter numerator denominator linePoint
    fun_prop
  simpa only [Function.comp_def,phi_eq_rightFlow] using
    H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow.measurable.comp hm

theorem measurableSet_bridgeCut (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (pair : LineData×LineData) (t : ℝ) : MeasurableSet (bridgeCut E pair t) := by
  exact hE.preimage ((measurable_phi pair).comp (measurable_const.prodMk measurable_id))

theorem BridgeGood_outer_flags (E : Set CoordinatePoint) (pair : LineData×LineData)
    (t : ℝ) (hd : denominator (pair,t)≠0)
    (h : H3HorizontalIncidenceNullTransfer.BridgeGood E (forward (pair,t))) :
    linePhaseFlag (outerCut E pair.1) t ∧
      linePhaseFlag (outerCut E pair.2) (secondParameter (pair,t)) := by
  constructor
  · exact outerFlag_of_pointed E pair.1 t h.1
  · apply outerFlag_of_pointed E pair.2 (secondParameter (pair,t))
    have hp := h.2.2.2
    rw [H3HorizontalIncidenceNullTransfer.rightFlow_forward_endpoint (pair,t) hd] at hp
    exact hp

theorem BridgeGood_outer_rays (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (pair : LineData×LineData) (t : ℝ) (hd : denominator (pair,t)≠0)
    (h : H3HorizontalIncidenceNullTransfer.BridgeGood E (forward (pair,t))) :
    IsAERay (outerCut E pair.1) ∧ IsAERay (outerCut E pair.2) := by
  constructor
  · exact outerCut_ae_ray_of_pointed E hE pair.1 t h.1
  · apply outerCut_ae_ray_of_pointed E hE pair.2 (secondParameter (pair,t))
    have hp := h.2.2.2
    rw [H3HorizontalIncidenceNullTransfer.rightFlow_forward_endpoint (pair,t) hd] at hp
    exact hp

theorem BridgeGood_bridge_flags (E : Set CoordinatePoint) (pair : LineData×LineData)
    (t : ℝ)
    (h : H3HorizontalIncidenceNullTransfer.BridgeGood E (forward (pair,t))) :
    linePhaseFlag (bridgeCut E pair t) 0 ∧
      linePhaseFlag (bridgeCut E pair t) 1 := by
  have h0 := h.2.1.2
  have h1 := (old_phaseGoodAtTime_reanchor E (forward (pair,t)).2
    (forward (pair,t)).1.1 1).mpr h.2.2.1.2
  change linePhaseFlag
    (H3CoordinateIdentification.lineCut E (forward (pair,t)).2
      (forward (pair,t)).1.1) 0 at h0
  change linePhaseFlag
    (H3CoordinateIdentification.lineCut E (forward (pair,t)).2
      (forward (pair,t)).1.1) 1 at h1
  have hs : bridgeCut E pair t=
      H3CoordinateIdentification.lineCut E (forward (pair,t)).2
        (forward (pair,t)).1.1 := by
    ext lambda
    change phi pair t lambda∈E ↔
      H3CoordinateIdentification.rightFlow (forward (pair,t)).2
        lambda (forward (pair,t)).1.1∈E
    rw [phi_eq_rightFlow]
  constructor
  · simpa only [hs] using h0
  · simpa only [hs] using h1

theorem ae_between_phase_endpoints (C : Set ℝ) (hC : MeasurableSet C)
    (hm : RealAENoAlternation.AENoAlternation C)
    (h0 : (0 : ℝ)∈phaseInterior (volume : Measure ℝ) C)
    (h1 : (1 : ℝ)∈phaseInterior (volume : Measure ℝ) C) :
    ∀ᵐ lambda : ℝ ∂volume.restrict (Ioo (1/4 : ℝ) (3/4)),lambda∈C := by
  have hc := convex_iff_ordConnected.mp (RealAENoAlternation.phaseInterior_convex C hC hm)
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [RealAENoAlternation.ae_eq_phaseInterior C hC hm] with lambda hlambda
  intro hK
  apply hlambda.mpr
  exact hc.out h0 h1 (by constructor <;> linarith only [hK.1,hK.2])

theorem ae_before_opposite_phase_endpoints (C : Set ℝ) (hC : MeasurableSet C)
    (hm : RealAENoAlternation.AENoAlternation C)
    (h0 : (0 : ℝ)∈phaseInterior (volume : Measure ℝ) C)
    (h1 : (1 : ℝ)∈phaseInterior (volume : Measure ℝ) Cᶜ) :
    ∀ᵐ lambda : ℝ ∂volume.restrict (Ioo (-3/4 : ℝ) (-1/4)),lambda∈C := by
  have hc := convex_iff_ordConnected.mp
    (RealAENoAlternation.phaseInterior_convex Cᶜ hC.compl
      (RealAENoAlternation.aeNoAlternation_compl hm))
  have hd := Set.disjoint_left.mp
    (phaseInteriors_disjoint_of_isOpenPosMeasure (volume : Measure ℝ) C hC)
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [RealAENoAlternation.ae_phase_cover C hC hm,
    RealAENoAlternation.ae_eq_phaseInterior C hC hm] with lambda hcover heq
  intro hK
  apply heq.mpr
  rcases hcover with hp | hn
  · exact hp
  · have hz : (0 : ℝ)∈phaseInterior (volume : Measure ℝ) Cᶜ :=
      hc.out hn h1 (by constructor <;> linarith only [hK.1,hK.2])
    exact (hd h0 hz).elim

/-- Both alternatives have rational endpoints and avoid the ruled-surface poles. -/
def bridgeWindow (b c : Bool) : Set ℝ :=
  if b=c then Ioo (1/4 : ℝ) (3/4) else Ioo (-3/4 : ℝ) (-1/4)

theorem bridgeWindow_spec (b c : Bool) :
    (bridgeWindow b c).Nonempty ∧
      (b=c → bridgeWindow b c⊆Ioo (0 : ℝ) 1) ∧
      (b≠c → bridgeWindow b c⊆Ioo (-1 : ℝ) 0) := by
  by_cases h : b=c
  · rw [bridgeWindow,if_pos h]
    refine ⟨⟨1/2,by norm_num⟩,?_,?_⟩
    · intro _ x hx
      constructor <;> linarith only [hx.1,hx.2]
    · intro hn
      exact (hn h).elim
  · rw [bridgeWindow,if_neg h]
    refine ⟨⟨-1/2,by norm_num⟩,?_,?_⟩
    · intro he
      exact (h he).elim
    · intro _ x hx
      constructor <;> linarith only [hx.1,hx.2]

theorem ae_bridgeWindow_of_flags (C : Set ℝ) (hC : MeasurableSet C)
    (hm : RealAENoAlternation.AENoAlternation C) (b c : Bool)
    (h0 : (0 : ℝ)∈phaseInterior (volume : Measure ℝ) (phasePick C b))
    (h1 : (1 : ℝ)∈phaseInterior (volume : Measure ℝ) (phasePick C c)) :
    ∀ᵐ lambda : ℝ ∂volume.restrict (bridgeWindow b c),lambda∈phasePick C b := by
  cases b <;> cases c
  · simpa [bridgeWindow,phasePick] using
      ae_between_phase_endpoints Cᶜ hC.compl
        (RealAENoAlternation.aeNoAlternation_compl hm)
        (by simpa [phasePick] using h0) (by simpa [phasePick] using h1)
  · simpa [bridgeWindow,phasePick] using
      ae_before_opposite_phase_endpoints Cᶜ hC.compl
        (RealAENoAlternation.aeNoAlternation_compl hm)
        (by simpa [phasePick] using h0) (by simpa [phasePick] using h1)
  · simpa [bridgeWindow,phasePick] using
      ae_before_opposite_phase_endpoints C hC hm
        (by simpa [phasePick] using h0) (by simpa [phasePick] using h1)
  · simpa [bridgeWindow,phasePick] using
      ae_between_phase_endpoints C hC hm
        (by simpa [phasePick] using h0) (by simpa [phasePick] using h1)

/-- Only actual endpoint flags are converted from phase signs to membership signs. -/
theorem ae_phi_bridgeWindow (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (pair : LineData×LineData) (t : ℝ) (hd : denominator (pair,t)≠0)
    (h : H3HorizontalIncidenceNullTransfer.BridgeGood E (forward (pair,t)))
    (b c : Bool)
    (hb : t∈phaseInterior (volume : Measure ℝ) (phasePick (outerCut E pair.1) b))
    (hc : secondParameter (pair,t)∈phaseInterior (volume : Measure ℝ)
      (phasePick (outerCut E pair.2) c)) :
    ∀ᵐ lambda : ℝ ∂volume.restrict (bridgeWindow b c),phi pair t lambda∈phasePick E b := by
  have hf := BridgeGood_outer_flags E pair t hd h
  have hm0 := linePhaseFlag_mem_iff (measurableSet_outerCut E hE pair.1) b hf.1 hb
  have hm1 := linePhaseFlag_mem_iff (measurableSet_outerCut E hE pair.2) c hf.2 hc
  have hbf := BridgeGood_bridge_flags E pair t h
  have hs0 : (0 : ℝ)∈bridgeCut E pair t ↔ b=true := by
    simpa only [bridgeCut,Set.mem_setOf_eq,phi_zero,outerCut] using hm0
  have hs1 : (1 : ℝ)∈bridgeCut E pair t ↔ c=true := by
    simpa only [bridgeCut,Set.mem_setOf_eq,phi_one pair t hd,outerCut] using hm1
  have h0 := linePhaseFlag_select b hbf.1 hs0
  have h1 := linePhaseFlag_select c hbf.2 hs1
  have hmono : RealAENoAlternation.AENoAlternation (bridgeCut E pair t) := by
    have hh := h.2.1.1
    simpa only [bridgeCut,H3CoordinateIdentification.lineCut,phi_eq_rightFlow] using hh
  have ha := ae_bridgeWindow_of_flags (bridgeCut E pair t)
    (measurableSet_bridgeCut E hE pair t) hmono b c h0 h1
  cases b <;> simpa only [phasePick,Bool.false_eq_true,ite_false,ite_true,
    bridgeCut,Set.mem_compl_iff,Set.mem_setOf_eq] using ha

/-- A countable rational outer window, explicit relative phase signs and a
genuine joint product-AE surface conclusion. No ambient phase interior occurs. -/
def PhaseRectangle (E : Set CoordinatePoint) (pair : LineData×LineData) : Prop :=
  discriminant pair.1 pair.2≠0 ∧
    IsAERay (outerCut E pair.1) ∧ IsAERay (outerCut E pair.2) ∧
      ∃a b : ℚ,∃c d : Bool,(a : ℝ)<b ∧
        (∀t : ℝ,t∈Ioo (a : ℝ) b →
          denominator (pair,t)≠0 ∧
            t∈phaseInterior (volume : Measure ℝ) (phasePick (outerCut E pair.1) c) ∧
              secondParameter (pair,t)∈phaseInterior (volume : Measure ℝ)
                (phasePick (outerCut E pair.2) d)) ∧
        ∀ᵐ z : ℝ×ℝ ∂(volume.restrict (Ioo (a : ℝ) b)).prod
          (volume.restrict (bridgeWindow c d)),phi pair z.1 z.2∈phasePick E c

theorem exists_phaseRectangle_of_ae_BridgeGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E) (pair : LineData×LineData)
    (hdisc : discriminant pair.1 pair.2≠0)
    (hflags : ∀ᵐ t : ℝ ∂volume,denominator (pair,t)≠0 ∧
      H3HorizontalIncidenceNullTransfer.BridgeGood E (forward (pair,t))) :
    PhaseRectangle E pair := by
  obtain ⟨t0,hd0,hg0⟩ := hflags.exists
  have hf0 := BridgeGood_outer_flags E pair t0 hd0 hg0
  obtain ⟨c,hc⟩ := linePhaseFlag_exists_phase hf0.1
  obtain ⟨d,hd⟩ := linePhaseFlag_exists_phase hf0.2
  have hrays := BridgeGood_outer_rays E hE pair t0 hd0 hg0
  have hn : Continuous (fun t : ℝ => numerator (pair,t)) := by
    unfold numerator
    fun_prop
  have hden : Continuous (fun t : ℝ => denominator (pair,t)) := by
    unfold denominator
    fun_prop
  have hs : ContinuousAt (fun t : ℝ => secondParameter (pair,t)) t0 :=
    hn.continuousAt.div hden.continuousAt hd0
  have hN0 : ∀ᶠ t : ℝ in 𝓝 t0,denominator (pair,t)≠0 :=
    hden.continuousAt.eventually ((isOpen_ne (x:=(0 : ℝ))).mem_nhds hd0)
  have hN1 : ∀ᶠ t : ℝ in 𝓝 t0,
      t∈phaseInterior (volume : Measure ℝ) (phasePick (outerCut E pair.1) c) :=
    (phaseInterior_isOpen (volume : Measure ℝ) _).mem_nhds hc
  have hN2 : ∀ᶠ t : ℝ in 𝓝 t0,
      secondParameter (pair,t)∈phaseInterior (volume : Measure ℝ)
        (phasePick (outerCut E pair.2) d) :=
    hs.eventually ((phaseInterior_isOpen (volume : Measure ℝ) _).mem_nhds hd)
  have hN := hN0.and (hN1.and hN2)
  obtain ⟨lo,hi,ht0,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  obtain ⟨a,hla,hat⟩ := exists_rat_btwn ht0.1
  obtain ⟨b,htb,hbu⟩ := exists_rat_btwn ht0.2
  have hab : (a : ℝ)<b := hat.trans htb
  have hJ : ∀t : ℝ,t∈Ioo (a : ℝ) b →
      denominator (pair,t)≠0 ∧
        t∈phaseInterior (volume : Measure ℝ) (phasePick (outerCut E pair.1) c) ∧
          secondParameter (pair,t)∈phaseInterior (volume : Measure ℝ)
            (phasePick (outerCut E pair.2) d) := by
    intro t ht
    exact hsub ⟨hla.trans ht.1,ht.2.trans hbu⟩
  have hF : MeasurableSet (phasePick E c) := by
    cases c
    · simpa only [phasePick,Bool.false_eq_true,ite_false] using hE.compl
    · simpa only [phasePick,ite_true] using hE
  have hJoint : MeasurableSet {z : ℝ×ℝ | phi pair z.1 z.2∈phasePick E c} :=
    hF.preimage (measurable_phi pair)
  have hrows : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (a : ℝ) b),
      ∀ᵐ lambda : ℝ ∂volume.restrict (bridgeWindow c d),
        phi pair t lambda∈phasePick E c := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hflags] with t ht
    intro htJ
    exact ae_phi_bridgeWindow E hE pair t ht.1 ht.2 c d (hJ t htJ).2.1
      (hJ t htJ).2.2
  exact ⟨hdisc,hrays.1,hrays.2,a,b,c,d,hab,hJ,
    (Measure.ae_prod_iff_ae_ae hJoint).mpr hrows⟩

theorem ae_phaseRectangle (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    ∀ᵐ pair : LineData×LineData ∂volume,PhaseRectangle E pair := by
  filter_upwards [H3HorizontalIncidenceNullTransfer.ae_pair_time_BridgeGood E hE hpg]
    with pair hp
  exact exists_phaseRectangle_of_ae_BridgeGood E hE pair hp.1 hp.2

/-- Actual all-direction/all-box ordered-time zero defects instantiate every
flag premise. No ambient-phase coverage or line-ray hypothesis remains. -/
theorem ae_phaseRectangle_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(t : ℝ×(ℝ×ℝ)),
      t.1<t.2.1 → t.2.1<t.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v t=0) :
    ∀ᵐ pair : LineData×LineData ∂volume,PhaseRectangle E pair :=
  ae_phaseRectangle E hE
    (H3HorizontalIncidenceNullTransfer.ae_old_pointedGood_of_zero_box_defects E hE hzero)

end RicciVerification.H3IncidencePhaseRectangles
end

#print axioms RicciVerification.H3IncidencePhaseRectangles.phasePick
#print axioms RicciVerification.H3IncidencePhaseRectangles.linePhaseFlag
#print axioms RicciVerification.H3IncidencePhaseRectangles.linePhaseFlag_exists_phase
#print axioms RicciVerification.H3IncidencePhaseRectangles.linePhaseFlag_select
#print axioms RicciVerification.H3IncidencePhaseRectangles.linePhaseFlag_mem_iff
#print axioms RicciVerification.H3IncidencePhaseRectangles.linePhaseFlag_between_same_phase
#print axioms RicciVerification.H3IncidencePhaseRectangles.linePhaseFlag_after_opposite_phase
#print axioms RicciVerification.H3IncidencePhaseRectangles.IsAERay
#print axioms RicciVerification.H3IncidencePhaseRectangles.aeNoAlternation_of_shift
#print axioms RicciVerification.H3IncidencePhaseRectangles.outerCut
#print axioms RicciVerification.H3IncidencePhaseRectangles.rightFlow_linePoint
#print axioms RicciVerification.H3IncidencePhaseRectangles.lineCut_linePoint
#print axioms RicciVerification.H3IncidencePhaseRectangles.measurableSet_outerCut
#print axioms RicciVerification.H3IncidencePhaseRectangles.old_phaseGoodAtTime_reanchor
#print axioms RicciVerification.H3IncidencePhaseRectangles.outerFlag_of_pointed
#print axioms RicciVerification.H3IncidencePhaseRectangles.outerCut_ae_ray_of_pointed
#print axioms RicciVerification.H3IncidencePhaseRectangles.bridgeCut
#print axioms RicciVerification.H3IncidencePhaseRectangles.phi_eq_rightFlow
#print axioms RicciVerification.H3IncidencePhaseRectangles.measurable_phi
#print axioms RicciVerification.H3IncidencePhaseRectangles.measurableSet_bridgeCut
#print axioms RicciVerification.H3IncidencePhaseRectangles.BridgeGood_outer_flags
#print axioms RicciVerification.H3IncidencePhaseRectangles.BridgeGood_outer_rays
#print axioms RicciVerification.H3IncidencePhaseRectangles.BridgeGood_bridge_flags
#print axioms RicciVerification.H3IncidencePhaseRectangles.ae_between_phase_endpoints
#print axioms RicciVerification.H3IncidencePhaseRectangles.ae_before_opposite_phase_endpoints
#print axioms RicciVerification.H3IncidencePhaseRectangles.bridgeWindow
#print axioms RicciVerification.H3IncidencePhaseRectangles.bridgeWindow_spec
#print axioms RicciVerification.H3IncidencePhaseRectangles.ae_bridgeWindow_of_flags
#print axioms RicciVerification.H3IncidencePhaseRectangles.ae_phi_bridgeWindow
#print axioms RicciVerification.H3IncidencePhaseRectangles.PhaseRectangle
#print axioms RicciVerification.H3IncidencePhaseRectangles.exists_phaseRectangle_of_ae_BridgeGood
#print axioms RicciVerification.H3IncidencePhaseRectangles.ae_phaseRectangle
#print axioms RicciVerification.H3IncidencePhaseRectangles.ae_phaseRectangle_of_zero_box_defects
