module

public import RicciVerification.H3IncidencePhaseRectangles
public import RicciVerification.H3PointDirectionLineCoordinates
public import RicciVerification.H3SupportedEndpointPhase
public import RicciVerification.H3TwoLegLineMassTransfer
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Deterministic two-leg phase forcing with the actual backtracking geometry.

This module implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review AI authored these new
bodies and is excluded from independent review. Root's actual supported-endpoint
and fixed-target inverse arguments, Source's relative-real-phase lemmas, and the
separately credited actual H3 flow/chart suppliers retain their own provenance.
Canonical product topology, same-space differentiable null images, restricted
support, AE selection and real calculus retain the pinned Mathlib Apache 2.0
notices, including Sebastien Gouezel, Yury Kudryashov, Floris van Doorn, Gabriel
Ebner, Jon Bannon and Jireh Loreaux and the original pinned contributors.

The residual witness inputs are explicit: a common open line neighborhood W,
positive target-phase physical-X-window mass for both actual legs at nested-AE
configurations, and the four actual pointed/relative-phase flags at nested-AE
configurations. No fixed starting point is substituted into such an AE statement.
Root's line-witness/Fubini suppliers are intended to discharge these inputs.

The opposite-support route is p < q0 < z < y and the legs are p -> y -> z.
The second leg therefore has NEGATIVE X speed. The same-support route is
p < mid < z < q0 and both legs have positive X speed. Strict inequalities and
continuity construct a genuine OPEN product of base and leg neighborhoods.
The desired AE endpoint-error conclusion is derived on that open leg region.

A one-dimensional affine NULL-IMAGE argument extracts a relative time-phase
witness from positive physical line mass. It neither claims arbitrary-speed MP
nor pulls back an ambient null set from a fixed starting point.
The final support lemma keeps the starting set S and target set F DISTINCT.
It generalizes Root's unchanged same-set supported-endpoint supplier.
No ambient phase coverage, CK classification or Naor--Young is assumed/proved.
The geometry is motivated by corrected Cheeger--Kleiner arXiv:0907.3295v2.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace RicciVerification.H3TwoLegPhaseForcing
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart EssentialPhase
open H3IncidencePhaseRectangles
open H3TwoLegBasepointContinuity
attribute [local instance] Classical.propDecidable

abbrev Configuration := CoordinatePoint×Legs

def firstPoint (q : Configuration) : CoordinatePoint :=
  H3CoordinateIdentification.rightFlow q.2.1 1 q.1

def lastPoint (q : Configuration) : CoordinatePoint :=
  H3CoordinateIdentification.rightFlow q.2.2 1 (firstPoint q)

def firstLine (q : Configuration) : LineData :=
  H3PointDirectionLineCoordinates.lineParameters q.1 q.2.1

def secondLine (q : Configuration) : LineData :=
  H3PointDirectionLineCoordinates.lineParameters (firstPoint q) q.2.2

def witnessMass (F : Set CoordinatePoint) (lo hi : ℝ) (l : LineData) : ℝ≥0∞ :=
  (volume : Measure ℝ) (Ioo lo hi∩outerCut F l)

def configurationLineMasses (F : Set CoordinatePoint) (W : Set LineData)
    (lo hi : ℝ) (q : Configuration) : Prop :=
  (q.2.1.1≠0 → firstLine q∈W → 0<witnessMass F lo hi (firstLine q)) ∧
    (q.2.2.1≠0 → secondLine q∈W → 0<witnessMass F lo hi (secondLine q))

def sourcePhase (F : Set CoordinatePoint) (backtrack : Bool) : Set CoordinatePoint :=
  if backtrack then Fᶜ else F

def routeOrder (backtrack : Bool) (lo hi : ℝ) (q : Configuration) : Prop :=
  0<q.2.1.1 ∧ if backtrack then
    q.2.2.1<0 ∧ q.1.1.1<lo ∧ hi<(lastPoint q).1.1
  else 0<q.2.2.1 ∧ (lastPoint q).1.1<lo

def forcingRegion (backtrack : Bool) (W : Set LineData) (lo hi : ℝ) : Set Configuration :=
  {q | routeOrder backtrack lo hi q ∧ firstLine q∈W ∧ secondLine q∈W}

def lineLeg (l : LineData) (delta : ℝ) : Horizontal := (delta,delta*l.1)

def referenceLegs (l : LineData) (p mid z : ℝ) : Legs :=
  (lineLeg l (mid-p),lineLeg l (z-mid))

def referenceOrder (backtrack : Bool) (p mid z lo hi : ℝ) : Prop :=
  lo<hi ∧ if backtrack then p<lo ∧ hi<z ∧ z<mid
    else p<mid ∧ mid<z ∧ z<lo

theorem rightFlow_zero (v : Horizontal) (p : CoordinatePoint) :
    H3CoordinateIdentification.rightFlow v 0 p=p := by
  simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    zero_smul,coordinateMul]
  ext <;> simp

theorem rightFlow_x (v : Horizontal) (t : ℝ) (p : CoordinatePoint) :
    (H3CoordinateIdentification.rightFlow v t p).1.1=p.1.1+t*v.1 := by
  simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,Prod.smul_fst,smul_eq_mul]

theorem firstPoint_x (q : Configuration) : (firstPoint q).1.1=q.1.1.1+q.2.1.1 := by
  simpa only [firstPoint,one_mul] using rightFlow_x q.2.1 1 q.1

theorem lastPoint_x (q : Configuration) :
    (lastPoint q).1.1=(firstPoint q).1.1+q.2.2.1 := by
  simpa only [lastPoint,one_mul] using rightFlow_x q.2.2 1 (firstPoint q)

theorem endpointCoordinates_eq_lastPoint (p : CoordinatePoint) (u : Legs) :
    endpointCoordinates p u=lastPoint (p,u) := by
  unfold endpointCoordinates lastPoint firstPoint H3CoordinateIdentification.rightFlow
  simp only [endpoint,pointCoordinates_mul,Equiv.apply_symm_apply,one_smul]

theorem continuous_firstPoint : Continuous firstPoint := by
  have hc : Continuous (fun q : Configuration => ((q.2.1,(1 : ℝ)),q.1)) := by fun_prop
  exact H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow.comp hc

theorem continuous_lastPoint : Continuous lastPoint := by
  have hc : Continuous (fun q : Configuration => ((q.2.2,(1 : ℝ)),firstPoint q)) :=
    ((by fun_prop : Continuous (fun q : Configuration => (q.2.2,(1 : ℝ)))).prodMk
      continuous_firstPoint)
  exact H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow.comp hc

theorem measurable_lineCut (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (v : Horizontal) (p : CoordinatePoint) :
    MeasurableSet (H3CoordinateIdentification.lineCut F v p) := by
  have hc : Continuous (fun t : ℝ => ((v,t),p)) := by fun_prop
  exact hF.preimage
    (H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow.comp hc).measurable

/-- Positive physical line mass gives an actual RELATIVE time-phase witness.
The only null-image map is R -> R, so no dimension-changing theorem is used. -/
theorem phase_time_witness (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (p : CoordinatePoint) (v : Horizontal) (hv : v.1≠0) (lo hi : ℝ)
    (hm : RealAENoAlternation.AENoAlternation (H3CoordinateIdentification.lineCut F v p))
    (hpos : 0<witnessMass F lo hi (H3PointDirectionLineCoordinates.lineParameters p v)) :
    ∃s : ℝ,p.1.1+s*v.1∈Ioo lo hi ∧
      s∈phaseInterior (volume : Measure ℝ) (H3CoordinateIdentification.lineCut F v p) := by
  let C : Set ℝ := H3CoordinateIdentification.lineCut F v p
  let N : Set ℝ := C\phaseInterior (volume : Measure ℝ) C
  have hC : MeasurableSet C := measurable_lineCut F hF v p
  have hN : (volume : Measure ℝ) N=0 := by
    have ha := RealAENoAlternation.ae_eq_phaseInterior C hC hm
    apply measure_mono_null ?_ (ae_iff.mp ha)
    intro t ht
    exact fun he => ht.2 (he.mp ht.1)
  let f : ℝ→ℝ := fun s => p.1.1+s*v.1
  have hd : DifferentiableOn ℝ f N := by
    dsimp only [f]
    fun_prop
  have himage : (volume : Measure ℝ) (f '' N)=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hN
  have hnot : ∀ᵐ t : ℝ ∂volume,t∉f '' N :=
    measure_eq_zero_iff_ae_notMem.mp himage
  obtain ⟨t,ht,htnot⟩ := exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae hnot)
  let s : ℝ := (t-p.1.1)/v.1
  have he : p.1.1+s*v.1=t := by
    dsimp only [s]
    field_simp [hv]
    <;> ring
  have hsC : s∈C := by
    change H3CoordinateIdentification.rightFlow v s p∈F
    rw [H3PointDirectionLineCoordinates.rightFlow_linePoint p v s hv,he]
    exact ht.2
  have hs : s∈phaseInterior (volume : Measure ℝ) C := by
    by_contra hn
    exact htnot ⟨s,⟨hsC,hn⟩,he⟩
  exact ⟨s,by rw [he];exact ht.1,hs⟩

theorem start_relative_phase (F : Set CoordinatePoint) (p : CoordinatePoint) (v : Horizontal)
    (hpg : H3CoordinateIdentification.pointedGood F v p) (hp : p∈F) :
    (0 : ℝ)∈phaseInterior (volume : Measure ℝ) (H3CoordinateIdentification.lineCut F v p) := by
  rcases hpg.2 with h | h
  · exact h.2
  · exact (h.1 (by simpa only [rightFlow_zero] using hp)).elim

theorem start_relative_opposite_phase (F : Set CoordinatePoint) (p : CoordinatePoint)
    (v : Horizontal) (hpg : H3CoordinateIdentification.pointedGood F v p) (hp : p∉F) :
    (0 : ℝ)∈phaseInterior (volume : Measure ℝ) (H3CoordinateIdentification.lineCut F v p)ᶜ := by
  rcases hpg.2 with h | h
  · exact (hp (by simpa only [rightFlow_zero] using h.1)).elim
  · exact h.2

theorem end_linePhaseFlag (F : Set CoordinatePoint) (p : CoordinatePoint) (v : Horizontal)
    (hpg : H3CoordinateIdentification.pointedGood F v
      (H3CoordinateIdentification.rightFlow v 1 p)) :
    linePhaseFlag (H3CoordinateIdentification.lineCut F v p) 1 := by
  exact (old_phaseGoodAtTime_reanchor F v p 1).mpr hpg.2

theorem end_mem_of_same_start_far_witness
    (F : Set CoordinatePoint) (hF : MeasurableSet F) (p : CoordinatePoint) (v : Horizontal)
    (lo hi : ℝ) (hp : p∈F)
    (hstart : H3CoordinateIdentification.pointedGood F v p)
    (hend : H3CoordinateIdentification.pointedGood F v
      (H3CoordinateIdentification.rightFlow v 1 p))
    (horder : (0<v.1 ∧ (H3CoordinateIdentification.rightFlow v 1 p).1.1<lo) ∨
      (v.1<0 ∧ hi<(H3CoordinateIdentification.rightFlow v 1 p).1.1))
    (hmass : 0<witnessMass F lo hi (H3PointDirectionLineCoordinates.lineParameters p v)) :
    H3CoordinateIdentification.rightFlow v 1 p∈F := by
  have hv : v.1≠0 := horder.elim (fun h => h.1.ne') (fun h => h.1.ne)
  obtain ⟨s,hsJ,hsPhase⟩ := phase_time_witness F hF p v hv lo hi hstart.1 hmass
  have hs : 1<s := by
    by_contra hn
    have hs1 : s≤1 := le_of_not_gt hn
    rcases horder with h | h
    · have hm := mul_le_mul_of_nonneg_right hs1 h.1.le
      rw [rightFlow_x] at h
      nlinarith only [hm,hsJ.1,h.2]
    · have hm := mul_le_mul_of_nonpos_right hs1 h.1.le
      rw [rightFlow_x] at h
      nlinarith only [hm,hsJ.2,h.2]
  exact linePhaseFlag_between_same_phase
    (H3CoordinateIdentification.lineCut F v p) (measurable_lineCut F hF v p) hstart.1
      0 1 s (by norm_num) hs.le (start_relative_phase F p v hstart hp) hsPhase
        (end_linePhaseFlag F p v hend)

theorem end_mem_of_opposite_start_between_witness
    (F : Set CoordinatePoint) (hF : MeasurableSet F) (p : CoordinatePoint) (v : Horizontal)
    (lo hi : ℝ) (hp : p∉F)
    (hstart : H3CoordinateIdentification.pointedGood F v p)
    (hend : H3CoordinateIdentification.pointedGood F v
      (H3CoordinateIdentification.rightFlow v 1 p))
    (hv : 0<v.1) (hlo : p.1.1<lo)
    (hhi : hi<(H3CoordinateIdentification.rightFlow v 1 p).1.1)
    (hmass : 0<witnessMass F lo hi (H3PointDirectionLineCoordinates.lineParameters p v)) :
    H3CoordinateIdentification.rightFlow v 1 p∈F := by
  obtain ⟨s,hsJ,hsPhase⟩ := phase_time_witness F hF p v hv.ne' lo hi hstart.1 hmass
  have hs0 : 0<s := by
    by_contra hn
    have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hv.le
    nlinarith only [hm,hlo,hsJ.1]
  have hs1 : s<1 := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hv.le
    rw [rightFlow_x] at hhi
    nlinarith only [hm,hhi,hsJ.2]
  exact linePhaseFlag_after_opposite_phase
    (H3CoordinateIdentification.lineCut F v p) (measurable_lineCut F hF v p) hstart.1
      0 s 1 hs0 hs1 (start_relative_opposite_phase F p v hstart hp) hsPhase
        (end_linePhaseFlag F p v hend)

theorem route_speeds_ne (backtrack : Bool) (lo hi : ℝ) (q : Configuration)
    (h : routeOrder backtrack lo hi q) : q.2.1.1≠0 ∧ q.2.2.1≠0 := by
  cases backtrack
  · change 0<q.2.1.1 ∧ 0<q.2.2.1 ∧ (lastPoint q).1.1<lo at h
    exact ⟨h.1.ne',h.2.1.ne'⟩
  · change 0<q.2.1.1 ∧ q.2.2.1<0 ∧ q.1.1.1<lo ∧ hi<(lastPoint q).1.1 at h
    exact ⟨h.1.ne',h.2.1.ne⟩

theorem continuousAt_firstLine (q : Configuration) (hv : q.2.1.1≠0) :
    ContinuousAt firstLine q := by
  have hc : Continuous (fun z : Configuration => ((z.1,z.2.1) :
      H3PointDirectionLineCoordinates.PointDirection)) := by fun_prop
  change ContinuousAt (H3PointDirectionLineCoordinates.lineParameterMap ∘
    (fun z : Configuration => (z.1,z.2.1))) q
  exact ContinuousAt.comp (f:=fun z : Configuration => (z.1,z.2.1))
    (g:=H3PointDirectionLineCoordinates.lineParameterMap)
    (H3PointDirectionLineCoordinates.contDiffAt_lineParameterMap
      (q.1,q.2.1) hv).continuousAt (hc.continuousAt (x:=q))

theorem continuousAt_secondLine (q : Configuration) (hw : q.2.2.1≠0) :
    ContinuousAt secondLine q := by
  have hc : Continuous (fun z : Configuration => ((firstPoint z,z.2.2) :
      H3PointDirectionLineCoordinates.PointDirection)) :=
    continuous_firstPoint.prodMk (by fun_prop)
  change ContinuousAt (H3PointDirectionLineCoordinates.lineParameterMap ∘
    (fun z : Configuration => (firstPoint z,z.2.2))) q
  exact ContinuousAt.comp (f:=fun z : Configuration => (firstPoint z,z.2.2))
    (g:=H3PointDirectionLineCoordinates.lineParameterMap)
    (H3PointDirectionLineCoordinates.contDiffAt_lineParameterMap
      (firstPoint q,q.2.2) hw).continuousAt (hc.continuousAt (x:=q))

theorem isOpen_routeOrder (backtrack : Bool) (lo hi : ℝ) :
    IsOpen {q : Configuration | routeOrder backtrack lo hi q} := by
  have hv : Continuous (fun q : Configuration => q.2.1.1) := by fun_prop
  have hw : Continuous (fun q : Configuration => q.2.2.1) := by fun_prop
  have hp : Continuous (fun q : Configuration => q.1.1.1) := by fun_prop
  have hz : Continuous (fun q : Configuration => (lastPoint q).1.1) :=
    continuous_lastPoint.fst.fst
  cases backtrack
  · change IsOpen {q : Configuration |
      0<q.2.1.1 ∧ 0<q.2.2.1 ∧ (lastPoint q).1.1<lo}
    exact (isOpen_lt continuous_const hv).inter
      ((isOpen_lt continuous_const hw).inter (isOpen_lt hz continuous_const))
  · change IsOpen {q : Configuration |
      0<q.2.1.1 ∧ q.2.2.1<0 ∧ q.1.1.1<lo ∧ hi<(lastPoint q).1.1}
    exact (isOpen_lt continuous_const hv).inter
      ((isOpen_lt hw continuous_const).inter
        ((isOpen_lt hp continuous_const).inter (isOpen_lt continuous_const hz)))

theorem forcingRegion_isOpen (backtrack : Bool) (W : Set LineData) (hW : IsOpen W)
    (lo hi : ℝ) : IsOpen (forcingRegion backtrack W lo hi) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  change routeOrder backtrack lo hi q ∧ firstLine q∈W ∧ secondLine q∈W at hq
  have hs := route_speeds_ne backtrack lo hi q hq.1
  have h1 := (continuousAt_firstLine q hs.1).eventually (hW.mem_nhds hq.2.1)
  have h2 := (continuousAt_secondLine q hs.2).eventually (hW.mem_nhds hq.2.2)
  have ho : ∀ᶠ z : Configuration in 𝓝 q,routeOrder backtrack lo hi z :=
    (isOpen_routeOrder backtrack lo hi).mem_nhds hq.1
  exact Filter.Eventually.and ho (Filter.Eventually.and h1 h2)

theorem configuration_forces_target
    (F : Set CoordinatePoint) (hF : MeasurableSet F) (backtrack : Bool)
    (W : Set LineData) (lo hi : ℝ) (q : Configuration)
    (hq : q∈forcingRegion backtrack W lo hi)
    (hstart : q.1∈sourcePhase F backtrack)
    (hflags : H3CoordinateIdentification.fourGoodFlags F q.1 q.2.1 q.2.2)
    (hmass : configurationLineMasses F W lo hi q) : lastPoint q∈F := by
  change routeOrder backtrack lo hi q ∧ firstLine q∈W ∧ secondLine q∈W at hq
  have hs := route_speeds_ne backtrack lo hi q hq.1
  have hm1 := hmass.1 hs.1 hq.2.1
  have hm2 := hmass.2 hs.2 hq.2.2
  have horder := hq.1
  cases backtrack
  · change 0<q.2.1.1 ∧ 0<q.2.2.1 ∧ (lastPoint q).1.1<lo at horder
    have hpF : q.1∈F := by simpa only [sourcePhase,Bool.false_eq_true,ite_false] using hstart
    have hmid : (firstPoint q).1.1<lo := by
      have he := lastPoint_x q
      linarith only [he,horder.2.1,horder.2.2]
    have hy : firstPoint q∈F :=
      end_mem_of_same_start_far_witness F hF q.1 q.2.1 lo hi hpF hflags.1 hflags.2.1
        (Or.inl ⟨horder.1,hmid⟩) hm1
    exact end_mem_of_same_start_far_witness F hF (firstPoint q) q.2.2 lo hi hy
      hflags.2.2.1 hflags.2.2.2 (Or.inl ⟨horder.2.1,horder.2.2⟩) hm2
  · change 0<q.2.1.1 ∧ q.2.2.1<0 ∧ q.1.1.1<lo ∧ hi<(lastPoint q).1.1 at horder
    have hpF : q.1∉F := by simpa only [sourcePhase,ite_true,Set.mem_compl_iff] using hstart
    have hmid : hi<(firstPoint q).1.1 := by
      have he := lastPoint_x q
      linarith only [he,horder.2.1,horder.2.2.2]
    have hy : firstPoint q∈F :=
      end_mem_of_opposite_start_between_witness F hF q.1 q.2.1 lo hi hpF
        hflags.1 hflags.2.1 horder.1 horder.2.2.1 hmid hm1
    exact end_mem_of_same_start_far_witness F hF (firstPoint q) q.2.2 lo hi hy
      hflags.2.2.1 hflags.2.2.2 (Or.inr ⟨horder.2.1,horder.2.2.2⟩) hm2

theorem rightFlow_lineLeg (l : LineData) (t delta : ℝ) :
    H3CoordinateIdentification.rightFlow (lineLeg l delta) 1 (linePoint l t)=
      linePoint l (t+delta) := by
  ext <;> simp only [H3CoordinateIdentification.rightFlow,pointCoordinates_horizontalExp,
    coordinateMul,lineLeg,linePoint,one_smul] <;> ring

theorem firstPoint_reference (l : LineData) (p mid z : ℝ) :
    firstPoint (linePoint l p,referenceLegs l p mid z)=linePoint l mid := by
  change H3CoordinateIdentification.rightFlow (lineLeg l (mid-p)) 1 (linePoint l p)=_
  rw [rightFlow_lineLeg]
  congr 1
  ring

theorem lastPoint_reference (l : LineData) (p mid z : ℝ) :
    lastPoint (linePoint l p,referenceLegs l p mid z)=linePoint l z := by
  unfold lastPoint
  rw [firstPoint_reference]
  change H3CoordinateIdentification.rightFlow (lineLeg l (z-mid)) 1 (linePoint l mid)=_
  rw [rightFlow_lineLeg]
  congr 1
  ring

theorem referenceOrder_start_lt_end (backtrack : Bool) (p mid z lo hi : ℝ)
    (h : referenceOrder backtrack p mid z lo hi) : p<z := by
  cases backtrack
  · change lo<hi ∧ p<mid ∧ mid<z ∧ z<lo at h
    exact h.2.1.trans h.2.2.1
  · change lo<hi ∧ p<lo ∧ hi<z ∧ z<mid at h
    exact h.2.1.trans (h.1.trans h.2.2.1)

theorem referenceLegs_sourcePatch (l : LineData) (p mid z : ℝ) (hpz : p<z) :
    referenceLegs l p mid z∈H3TwoLegXChart.sourcePatch := by
  change (mid-p)+(z-mid)≠0
  have h : 0<(mid-p)+(z-mid) := by linarith only [hpz]
  exact h.ne'

theorem reference_mem_forcingRegion (backtrack : Bool) (W : Set LineData)
    (l : LineData) (hl : l∈W) (p mid z lo hi : ℝ)
    (h : referenceOrder backtrack p mid z lo hi) :
    (linePoint l p,referenceLegs l p mid z)∈forcingRegion backtrack W lo hi := by
  have hr : routeOrder backtrack lo hi (linePoint l p,referenceLegs l p mid z) := by
    cases backtrack
    · change lo<hi ∧ p<mid ∧ mid<z ∧ z<lo at h
      change 0<mid-p ∧ 0<z-mid ∧
        (lastPoint (linePoint l p,referenceLegs l p mid z)).1.1<lo
      rw [lastPoint_reference]
      exact ⟨sub_pos.mpr h.2.1,sub_pos.mpr h.2.2.1,h.2.2.2⟩
    · change lo<hi ∧ p<lo ∧ hi<z ∧ z<mid at h
      change 0<mid-p ∧ z-mid<0 ∧ p<lo ∧
        hi<(lastPoint (linePoint l p,referenceLegs l p mid z)).1.1
      rw [lastPoint_reference]
      refine ⟨?_,sub_neg.mpr h.2.2.2,h.2.1,h.2.2.1⟩
      linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2]
  have hs := route_speeds_ne backtrack lo hi
    (linePoint l p,referenceLegs l p mid z) hr
  have hv : mid-p≠0 := hs.1
  have hw : z-mid≠0 := hs.2
  have hL1 : firstLine (linePoint l p,referenceLegs l p mid z)=l :=
    H3PointDirectionLineCoordinates.lineParameters_linePoint l p (mid-p) hv
  have hL2 : secondLine (linePoint l p,referenceLegs l p mid z)=l := by
    unfold secondLine
    rw [firstPoint_reference]
    exact H3PointDirectionLineCoordinates.lineParameters_linePoint l mid (z-mid) hw
  exact ⟨hr,by rw [hL1];exact hl,by rw [hL2];exact hl⟩

/-- The open product is CONSTRUCTED; it is not an input to phase forcing. -/
theorem exists_open_forcing_product (backtrack : Bool) (W : Set LineData)
    (hW : IsOpen W) (l : LineData) (hl : l∈W) (p mid z lo hi : ℝ)
    (h : referenceOrder backtrack p mid z lo hi) :
    ∃U : Set CoordinatePoint,∃B : Set Legs,IsOpen U ∧ linePoint l p∈U ∧
      IsOpen B ∧ referenceLegs l p mid z∈B ∧
        U×ˢB⊆forcingRegion backtrack W lo hi := by
  exact mem_nhds_prod_iff'.mp
    ((forcingRegion_isOpen backtrack W hW lo hi).mem_nhds
      (reference_mem_forcingRegion backtrack W l hl p mid z lo hi h))

def coordinateSlab (lo hi : ℝ) : Set CoordinatePoint := {p | p.1.1∈Ioo lo hi}

theorem coordinateSlab_isOpen (lo hi : ℝ) : IsOpen (coordinateSlab lo hi) := by
  exact isOpen_Ioo.preimage (by fun_prop : Continuous (fun p : CoordinatePoint => p.1.1))

theorem witnessMass_eq_lineMass (F : Set CoordinatePoint) (lo hi : ℝ) (l : LineData) :
    witnessMass F lo hi l=
      H3TwoLegLineMassTransfer.lineMass (F∩coordinateSlab lo hi) l := by
  unfold witnessMass H3TwoLegLineMassTransfer.lineMass
  congr 1
  ext t
  simp only [outerCut,coordinateSlab,linePoint,Set.mem_inter_iff,Set.mem_setOf_eq]
  tauto

/-- The actual Root two-leg Fubini/MP theorem pays BOTH moving-base mass inputs. -/
theorem ae_configurationLineMasses_of_ae_lines
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (W : Set LineData) (hW : MeasurableSet W) (lo hi : ℝ)
    (hline : ∀ᵐ l : LineData ∂(volume : Measure LineData).restrict W,
      0<witnessMass F lo hi l) :
    ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,configurationLineMasses F W lo hi (p,(v,w)) := by
  have hFm : MeasurableSet (F∩coordinateSlab lo hi) :=
    hF.inter (coordinateSlab_isOpen lo hi).measurableSet
  have hline' : ∀ᵐ l : LineData ∂(volume : Measure LineData).restrict W,
      0<H3TwoLegLineMassTransfer.lineMass (F∩coordinateSlab lo hi) l := by
    filter_upwards [hline] with l hl
    rw [←witnessMass_eq_lineMass]
    exact hl
  have hm := H3TwoLegLineMassTransfer.ae_both_legs_line_mass_of_ae_lines
    W hW (F∩coordinateSlab lo hi) hFm hline'
  filter_upwards [hm] with p hp
  filter_upwards [hp] with v hv
  filter_upwards [hv] with w hw
  constructor
  · intro hv0 hvW
    rw [witnessMass_eq_lineMass]
    exact hw.1 hv0 hvW
  · intro hw0 hwW
    rw [witnessMass_eq_lineMass]
    exact hw.2 hw0 hwW

/-- The AE endpoint-error set is a DERIVED conclusion on the constructed
open region, not a phase-fullness premise. -/
theorem ae_endpoint_error_on_product
    (F : Set CoordinatePoint) (hF : MeasurableSet F) (backtrack : Bool)
    (W : Set LineData) (lo hi : ℝ) (U : Set CoordinatePoint) (B : Set Legs)
    (hBo : IsOpen B) (hsub : U×ˢB⊆forcingRegion backtrack W lo hi)
    (hflags : ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F p v w)
    (hmass : ∀ᵐ p : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,configurationLineMasses F W lo hi (p,(v,w))) :
    ∀ᵐ x : CoordinatePoint ∂volume,x∈U → x∈sourcePhase F backtrack →
      (volume : Measure Legs) (B\{u : Legs | endpointCoordinates x u∈F})=0 := by
  filter_upwards [hflags,hmass] with x hxFlags hxMass
  intro hxU hxStart
  have hc : Continuous (fun u : Legs => lastPoint (x,u)) :=
    continuous_lastPoint.comp (continuous_const.prodMk continuous_id)
  have hG : MeasurableSet {u : Legs | u∈B → lastPoint (x,u)∈F} := by
    have he : {u : Legs | u∈B → lastPoint (x,u)∈F}=
        Bᶜ∪{u : Legs | lastPoint (x,u)∈F} := by
      ext u
      simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]
    rw [he]
    exact hBo.measurableSet.compl.union (hF.preimage hc.measurable)
  have hRows : ∀ᵐ v : Horizontal ∂volume,∀ᵐ w : Horizontal ∂volume,
      (v,w)∈B → lastPoint (x,(v,w))∈F := by
    filter_upwards [hxFlags,hxMass] with v hvFlags hvMass
    filter_upwards [hvFlags,hvMass] with w hwFlags hwMass
    intro huB
    exact configuration_forces_target F hF backtrack W lo hi (x,(v,w))
      (hsub ⟨hxU,huB⟩) hxStart hwFlags hwMass
  have hGood : ∀ᵐ u : Legs ∂volume,u∈B → lastPoint (x,u)∈F :=
    (Measure.ae_prod_iff_ae_ae hG).mpr hRows
  have hz := ae_iff.mp hGood
  have he : {u : Legs | ¬(u∈B → lastPoint (x,u)∈F)}=
      B\{u : Legs | endpointCoordinates x u∈F} := by
    ext u
    simp only [Set.mem_setOf_eq,Set.mem_sdiff,not_imp,endpointCoordinates_eq_lastPoint]
  rw [he] at hz
  exact hz

/-- The start-support set S and endpoint-target set F are genuinely separate.
Root's existing same-set specialization is left unchanged. -/
theorem target_phaseInterior_endpoint_of_supported_starts
    (S F : Set CoordinatePoint) (p0 : CoordinatePoint)
    (hp : p0∈phaseSupport (volume : Measure CoordinatePoint) S)
    (U0 : Set CoordinatePoint) (hU0o : IsOpen U0) (hpU0 : p0∈U0)
    (B : Set Legs) (hBo : IsOpen B) (u0 : Legs)
    (huB : u0∈B) (huX : u0∈H3TwoLegXChart.sourcePatch)
    (herror : ∀ᵐ x : CoordinatePoint ∂volume,x∈U0 → x∈S →
      (volume : Measure Legs) (B\{u : Legs | endpointCoordinates x u∈F})=0) :
    endpointCoordinates p0 u0∈phaseInterior (volume : Measure CoordinatePoint) F := by
  obtain ⟨U1,hU1o,hpU1,hrealize⟩ :=
    exists_open_basepoints_with_fixed_endpoint p0 B hBo u0 huB huX
  let V : Set CoordinatePoint := U0∩U1
  have hVo : IsOpen V := hU0o.inter hU1o
  have hpV : p0∈V := ⟨hpU0,hpU1⟩
  have hsupport : p0∈((volume : Measure CoordinatePoint).restrict S).support := hp
  have hpos : 0<(volume : Measure CoordinatePoint) (V∩S) := by
    have hh := (Measure.mem_support_iff_forall
      (μ:=((volume : Measure CoordinatePoint).restrict S)) p0).mp hsupport V (hVo.mem_nhds hpV)
    simpa only [Measure.restrict_apply hVo.measurableSet] using hh
  obtain ⟨x,hx,hxGood⟩ := exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae herror)
  obtain ⟨⟨hxU0,hxU1⟩,hxS⟩ := hx
  obtain ⟨u,huB',huX',huEndpoint⟩ := hrealize x hxU1
  have hxError : (volume : Measure Legs) (B\{u : Legs | endpointCoordinates x u∈F})=0 :=
    hxGood hxU0 hxS
  have hxPhase : endpointCoordinates x u∈phaseInterior (volume : Measure CoordinatePoint) F :=
    H3TwoLegPhasePropagation.endpoint_mem_phaseInterior_xPatch
      (pointCoordinates.symm x) B hBo F hxError u huB' huX'
  rw [huEndpoint] at hxPhase
  exact hxPhase

/-- Actual line-witness mass and four flags imply an essential target endpoint.
Both routes are included, with the opposite-support BACKTRACK order explicit
in referenceOrder. No open leg region or AE endpoint-error premise remains. -/
theorem reference_endpoint_phase_of_nearby_line_mass
    (F : Set CoordinatePoint) (hF : MeasurableSet F) (backtrack : Bool)
    (W : Set LineData) (hW : IsOpen W) (l : LineData) (hl : l∈W)
    (p mid z lo hi : ℝ) (horder : referenceOrder backtrack p mid z lo hi)
    (hp : linePoint l p∈phaseSupport (volume : Measure CoordinatePoint)
      (sourcePhase F backtrack))
    (hline : ∀ᵐ k : LineData ∂(volume : Measure LineData).restrict W,
      0<witnessMass F lo hi k)
    (hflags : ∀ᵐ x : CoordinatePoint ∂volume,∀ᵐ v : Horizontal ∂volume,
      ∀ᵐ w : Horizontal ∂volume,H3CoordinateIdentification.fourGoodFlags F x v w) :
    linePoint l z∈phaseInterior (volume : Measure CoordinatePoint) F := by
  obtain ⟨U,B,hUo,hpU,hBo,huB,hsub⟩ :=
    exists_open_forcing_product backtrack W hW l hl p mid z lo hi horder
  have hm := ae_configurationLineMasses_of_ae_lines F hF W hW.measurableSet lo hi hline
  have he := ae_endpoint_error_on_product F hF backtrack W lo hi U B hBo hsub hflags hm
  have hX := referenceLegs_sourcePatch l p mid z
    (referenceOrder_start_lt_end backtrack p mid z lo hi horder)
  have hphase := target_phaseInterior_endpoint_of_supported_starts
    (sourcePhase F backtrack) F (linePoint l p) hp U hUo hpU B hBo
      (referenceLegs l p mid z) huB hX he
  simpa only [endpointCoordinates_eq_lastPoint,lastPoint_reference] using hphase

end
end RicciVerification.H3TwoLegPhaseForcing

#print axioms RicciVerification.H3TwoLegPhaseForcing.Configuration
#print axioms RicciVerification.H3TwoLegPhaseForcing.firstPoint
#print axioms RicciVerification.H3TwoLegPhaseForcing.lastPoint
#print axioms RicciVerification.H3TwoLegPhaseForcing.firstLine
#print axioms RicciVerification.H3TwoLegPhaseForcing.secondLine
#print axioms RicciVerification.H3TwoLegPhaseForcing.witnessMass
#print axioms RicciVerification.H3TwoLegPhaseForcing.configurationLineMasses
#print axioms RicciVerification.H3TwoLegPhaseForcing.sourcePhase
#print axioms RicciVerification.H3TwoLegPhaseForcing.routeOrder
#print axioms RicciVerification.H3TwoLegPhaseForcing.forcingRegion
#print axioms RicciVerification.H3TwoLegPhaseForcing.lineLeg
#print axioms RicciVerification.H3TwoLegPhaseForcing.referenceLegs
#print axioms RicciVerification.H3TwoLegPhaseForcing.referenceOrder
#print axioms RicciVerification.H3TwoLegPhaseForcing.rightFlow_zero
#print axioms RicciVerification.H3TwoLegPhaseForcing.rightFlow_x
#print axioms RicciVerification.H3TwoLegPhaseForcing.firstPoint_x
#print axioms RicciVerification.H3TwoLegPhaseForcing.lastPoint_x
#print axioms RicciVerification.H3TwoLegPhaseForcing.endpointCoordinates_eq_lastPoint
#print axioms RicciVerification.H3TwoLegPhaseForcing.continuous_firstPoint
#print axioms RicciVerification.H3TwoLegPhaseForcing.continuous_lastPoint
#print axioms RicciVerification.H3TwoLegPhaseForcing.measurable_lineCut
#print axioms RicciVerification.H3TwoLegPhaseForcing.phase_time_witness
#print axioms RicciVerification.H3TwoLegPhaseForcing.start_relative_phase
#print axioms RicciVerification.H3TwoLegPhaseForcing.start_relative_opposite_phase
#print axioms RicciVerification.H3TwoLegPhaseForcing.end_linePhaseFlag
#print axioms RicciVerification.H3TwoLegPhaseForcing.end_mem_of_same_start_far_witness
#print axioms RicciVerification.H3TwoLegPhaseForcing.end_mem_of_opposite_start_between_witness
#print axioms RicciVerification.H3TwoLegPhaseForcing.route_speeds_ne
#print axioms RicciVerification.H3TwoLegPhaseForcing.continuousAt_firstLine
#print axioms RicciVerification.H3TwoLegPhaseForcing.continuousAt_secondLine
#print axioms RicciVerification.H3TwoLegPhaseForcing.isOpen_routeOrder
#print axioms RicciVerification.H3TwoLegPhaseForcing.forcingRegion_isOpen
#print axioms RicciVerification.H3TwoLegPhaseForcing.configuration_forces_target
#print axioms RicciVerification.H3TwoLegPhaseForcing.rightFlow_lineLeg
#print axioms RicciVerification.H3TwoLegPhaseForcing.firstPoint_reference
#print axioms RicciVerification.H3TwoLegPhaseForcing.lastPoint_reference
#print axioms RicciVerification.H3TwoLegPhaseForcing.referenceOrder_start_lt_end
#print axioms RicciVerification.H3TwoLegPhaseForcing.referenceLegs_sourcePatch
#print axioms RicciVerification.H3TwoLegPhaseForcing.reference_mem_forcingRegion
#print axioms RicciVerification.H3TwoLegPhaseForcing.exists_open_forcing_product
#print axioms RicciVerification.H3TwoLegPhaseForcing.coordinateSlab
#print axioms RicciVerification.H3TwoLegPhaseForcing.coordinateSlab_isOpen
#print axioms RicciVerification.H3TwoLegPhaseForcing.witnessMass_eq_lineMass
#print axioms RicciVerification.H3TwoLegPhaseForcing.ae_configurationLineMasses_of_ae_lines
#print axioms RicciVerification.H3TwoLegPhaseForcing.ae_endpoint_error_on_product
#print axioms RicciVerification.H3TwoLegPhaseForcing.target_phaseInterior_endpoint_of_supported_starts
#print axioms RicciVerification.H3TwoLegPhaseForcing.reference_endpoint_phase_of_nearby_line_mass