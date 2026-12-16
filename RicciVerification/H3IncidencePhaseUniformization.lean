module

public import RicciVerification.H3IncidencePhaseRectangles
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One fixed rational phase rectangle on a positive measurable family.

This is a separately authorized exclusive draft authored by the source_inventory
AI, which also authored the imported PhaseRectangles, real no-alternation,
phase-transport and pointed-flag suppliers. The author is excluded from
independent body reviews of this module. The primary and mathematical_review
authors of the actual incidence, coordinate and ruled-surface suppliers retain
their separately recorded credits. No Lean, native checks, SSH, native logs or
Comparator were run by this author.

The uniformization uses a COUNTABLE code (two rational endpoints, two Bool
labels). Its actual coded pair family is Borel: the opposite-phase surface
error has measurable section mass, the discriminant is continuous, and a
positive product of the two endpoint denominators is a continuous strict
inequality. The endpoint product forces denominator != 0 on the ENTIRE closed
time interval. A rectangle furnished by PhaseRectangles belongs to a coded
family after a rational shrinking inside a neighborhood where the denominator
has a fixed nonzero sign.

A canonical measurable null superset removes the exceptional pairs. The
countable union of the coded families covers almost every pair, so at least
one family has positive measure. This does not assume measurability of the
uncountable/existential PhaseRectangle predicate, select a measurable witness,
invoke Lusin on varying parameterizations, or assume finite ambient measure.
The final code and phase are chosen ONCE before every pair in the family.
Each selected pair retains both outer AE-ray properties, and its actual
surface is phase-full on the SAME J x K. The code's second Bool chooses the
positive/negative bridge window; this result does not assert a uniform choice
of every relative endpoint-phase witness from PhaseRectangle.

Canonical product/section-mass/Fubini interfaces retain Floris van Doorn's
and the original Mathlib measure contributors' pinned Apache 2.0 notices.
Canonical null supersets, countable null unions, AE filters, rational density,
real continuity and elementary ordered-ring results retain their original
pinned Mathlib attribution. Only local canonical product-Haar instances are
used when needed; no intrinsic H3 topology/measure instance is installed.

This pays positive measurable family uniformization only. The intersection
charts, surface-to-line mass application, ambient phase coverage/convexity,
H3 monotone-set classification and Naor--Young remain separate obligations.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false
namespace RicciVerification.H3IncidencePhaseUniformization
open Set MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal
open H3TwoLeg H3HorizontalIncidenceChart H3IncidenceRuledSurface
open H3IncidencePhaseRectangles
attribute [local instance] Classical.propDecidable

abbrev RectangleCode := (ℚ×ℚ)×(Bool×Bool)

def rectangleMeasure (q : RectangleCode) : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioo (q.1.1 : ℝ) q.1.2)).prod
    (volume.restrict (bridgeWindow q.2.1 q.2.2))

/-- Global Borel dependence; no continuity across an incidence pole is asserted. -/
theorem measurable_joint_phi :
    Measurable (fun z : (LineData×LineData)×(ℝ×ℝ) =>
      phi z.1 z.2.1 z.2.2) := by
  have hm : Measurable (fun z : (LineData×LineData)×(ℝ×ℝ) =>
      (((forward (z.1,z.2.1)).2,z.2.2),(forward (z.1,z.2.1)).1.1)) := by
    unfold forward secondParameter numerator denominator linePoint
    fun_prop
  simpa only [Function.comp_def,phi_eq_rightFlow] using
    H3HorizontalIncidenceNullTransfer.continuous_joint_oldRightFlow.measurable.comp hm

def surfaceErrorMass (E : Set CoordinatePoint) (q : RectangleCode)
    (pair : LineData×LineData) : ℝ≥0∞ :=
  rectangleMeasure q {z : ℝ×ℝ | phi pair z.1 z.2∉phasePick E q.2.1}

theorem measurable_surfaceErrorMass (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (q : RectangleCode) : Measurable (surfaceErrorMass E q) := by
  letI : SFinite (rectangleMeasure q) := by
    unfold rectangleMeasure
    infer_instance
  have hF : MeasurableSet (phasePick E q.2.1) := by
    cases h : q.2.1
    · simpa only [phasePick,h,Bool.false_eq_true,ite_false] using hE.compl
    · simpa only [phasePick,h,ite_true] using hE
  have hbad : MeasurableSet {z : (LineData×LineData)×(ℝ×ℝ) |
      phi z.1 z.2.1 z.2.2∉phasePick E q.2.1} :=
    hF.compl.preimage measurable_joint_phi
  exact measurable_measure_prodMk_left (ν:=rectangleMeasure q) hbad

/-- This is a concrete Borel family, not a set of arbitrarily selected witnesses. -/
def codedPairFamily (E : Set CoordinatePoint) (q : RectangleCode) :
    Set (LineData×LineData) :=
  {pair | (q.1.1 : ℝ)<q.1.2 ∧ discriminant pair.1 pair.2≠0 ∧
    0<denominator (pair,(q.1.1 : ℝ))*denominator (pair,(q.1.2 : ℝ)) ∧
      surfaceErrorMass E q pair=0}

theorem measurableSet_codedPairFamily (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (q : RectangleCode) : MeasurableSet (codedPairFamily E q) := by
  by_cases hab : (q.1.1 : ℝ)<q.1.2
  · have hD : Continuous (fun pair : LineData×LineData => discriminant pair.1 pair.2) := by
      unfold discriminant
      fun_prop
    have hdisc : MeasurableSet {pair : LineData×LineData |
        discriminant pair.1 pair.2≠0} :=
      ((isOpen_ne (x:=(0 : ℝ))).preimage hD).measurableSet
    have hP : Continuous (fun pair : LineData×LineData =>
        denominator (pair,(q.1.1 : ℝ))*denominator (pair,(q.1.2 : ℝ))) := by
      unfold denominator
      fun_prop
    have hpos : MeasurableSet {pair : LineData×LineData |
        0<denominator (pair,(q.1.1 : ℝ))*denominator (pair,(q.1.2 : ℝ))} :=
      (isOpen_Ioi.preimage hP).measurableSet
    have hmass : MeasurableSet {pair : LineData×LineData | surfaceErrorMass E q pair=0} :=
      measurableSet_eq_fun (measurable_surfaceErrorMass E hE q) measurable_const
    have he : codedPairFamily E q=
        {pair : LineData×LineData | discriminant pair.1 pair.2≠0} ∩
          ({pair : LineData×LineData |
            0<denominator (pair,(q.1.1 : ℝ))*denominator (pair,(q.1.2 : ℝ))} ∩
              {pair : LineData×LineData | surfaceErrorMass E q pair=0}) := by
      ext pair
      simp only [codedPairFamily,Set.mem_setOf_eq,Set.mem_inter_iff,hab,true_and]
    rw [he]
    exact hdisc.inter (hpos.inter hmass)
  · simpa [codedPairFamily,hab] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set (LineData×LineData)))

/-- The affine denominator cannot vanish between endpoints with positive product. -/
theorem denominator_ne_on_Icc_of_endpoint_product (pair : LineData×LineData)
    (a b : ℝ) (hp : 0<denominator (pair,a)*denominator (pair,b)) :
    ∀t : ℝ,t∈Icc a b → denominator (pair,t)≠0 := by
  intro t ht hz
  let slope : ℝ := pair.2.1-pair.1.1
  let offset : ℝ := pair.2.2.1-pair.1.2.1
  have hOffset : offset= -slope*t := by
    change slope*t+offset=0 at hz
    linarith only [hz]
  have he : denominator (pair,a)*denominator (pair,b)=
      slope^2*((a-t)*(b-t)) := by
    change (slope*a+offset)*(slope*b+offset)=_
    rw [hOffset]
    ring
  have hsign : (a-t)*(b-t)≤0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (sub_nonneg.mpr ht.2)
  have hnonpos : slope^2*((a-t)*(b-t))≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg slope) hsign
  rw [he] at hp
  exact (not_lt_of_ge hnonpos) hp

/-- Shrinking is proved inside an actual open nonzero-denominator neighborhood. -/
theorem rational_subinterval_with_positive_denominator_product
    (pair : LineData×LineData) (a b : ℚ) (hab : (a : ℝ)<b)
    (hD : ∀t : ℝ,t∈Ioo (a : ℝ) b → denominator (pair,t)≠0) :
    ∃a' b' : ℚ,(a' : ℝ)<b' ∧ Icc (a' : ℝ) b'⊆Ioo (a : ℝ) b ∧
      0<denominator (pair,(a' : ℝ))*denominator (pair,(b' : ℝ)) := by
  let t0 : ℝ := ((a : ℝ)+(b : ℝ))/2
  have ht0 : t0∈Ioo (a : ℝ) b := by
    dsimp only [t0]
    constructor <;> linarith only [hab]
  have hd0 : denominator (pair,t0)≠0 := hD t0 ht0
  have hp0 : 0<denominator (pair,t0)*denominator (pair,t0) :=
    mul_self_pos.mpr hd0
  have hc : Continuous (fun t : ℝ =>
      denominator (pair,t)*denominator (pair,t0)) := by
    unfold denominator
    fun_prop
  have hN : {t : ℝ | t∈Ioo (a : ℝ) b ∧
      0<denominator (pair,t)*denominator (pair,t0)}∈𝓝 t0 :=
    (isOpen_Ioo.inter (isOpen_Ioi.preimage hc)).mem_nhds ⟨ht0,hp0⟩
  obtain ⟨lo,hi,htI,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  obtain ⟨a',hla,hat⟩ := exists_rat_btwn htI.1
  obtain ⟨b',htb,hbu⟩ := exists_rat_btwn htI.2
  have hab' : (a' : ℝ)<b' := hat.trans htb
  have hclosed : Icc (a' : ℝ) b'⊆Ioo lo hi := by
    intro t ht
    exact ⟨hla.trans_le ht.1,ht.2.trans_lt hbu⟩
  have hleft := hsub (hclosed ⟨le_rfl,hab'.le⟩)
  have hright := hsub (hclosed ⟨hab'.le,le_rfl⟩)
  have hpositive : 0<denominator (pair,(a' : ℝ))*denominator (pair,(b' : ℝ)) := by
    have hm := mul_pos hleft.2 hright.2
    have he : 0<(denominator (pair,(a' : ℝ))*denominator (pair,(b' : ℝ)))*
        (denominator (pair,t0))^2 := by
      convert hm using 1 <;> ring
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn)
      (sq_nonneg (denominator (pair,t0)))
    exact (not_lt_of_ge hh) he
  exact ⟨a',b',hab',fun _ ht => (hsub (hclosed ht)).1,hpositive⟩

theorem phaseRectangle_mem_some_coded_family (E : Set CoordinatePoint)
    (pair : LineData×LineData) (h : PhaseRectangle E pair) :
    ∃q : RectangleCode,pair∈codedPairFamily E q := by
  rcases h with ⟨hdisc,_hRay1,_hRay2,a,b,c,d,hab,hJ,hSurface⟩
  obtain ⟨a',b',hab',hclosed,hproduct⟩ :=
    rational_subinterval_with_positive_denominator_product pair a b hab
      (fun t ht => (hJ t ht).1)
  let q : RectangleCode := ((a',b'),(c,d))
  have hsub : Ioo (a' : ℝ) b'⊆Ioo (a : ℝ) b := by
    intro t ht
    exact hclosed ⟨ht.1.le,ht.2.le⟩
  have hmeasure : rectangleMeasure q≤
      (volume.restrict (Ioo (a : ℝ) b)).prod (volume.restrict (bridgeWindow c d)) :=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hSurface' : ∀ᵐ z : ℝ×ℝ ∂rectangleMeasure q,
      phi pair z.1 z.2∈phasePick E q.2.1 :=
    hSurface.filter_mono (ae_mono hmeasure)
  refine ⟨q,?_⟩
  change (a' : ℝ)<b' ∧ discriminant pair.1 pair.2≠0 ∧
    0<denominator (pair,(a' : ℝ))*denominator (pair,(b' : ℝ)) ∧
      surfaceErrorMass E q pair=0
  exact ⟨hab',hdisc,hproduct,ae_iff.mp hSurface'⟩

/-- A countable AE cover of a nonzero measure has a positive-measure member.
No member measurability or finite ambient measure is required for this lemma. -/
theorem exists_positive_measure_member {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeBot (ae μ)] {ι : Type*} [Countable ι]
    (A : ι→Set X) (hcover : ∀ᵐ x ∂μ,∃i : ι,x∈A i) :
    ∃i : ι,0<μ (A i) := by
  by_contra hn
  have hzero : ∀i : ι,μ (A i)=0 := by
    intro i
    exact le_antisymm (le_of_not_gt (fun hp => hn ⟨i,hp⟩)) zero_le
  have hu : μ (⋃i : ι,A i)=0 := measure_iUnion_null hzero
  have hnot : ∀ᵐ x ∂μ,x∉⋃i : ι,A i :=
    measure_eq_zero_iff_ae_notMem.mp hu
  obtain ⟨x,hx,hnx⟩ := (hcover.and hnot).exists
  exact hnx (Set.mem_iUnion.mpr hx)

/-- ONE code and phase for EVERY selected pair; all sets and measures are actual. -/
def PositivePhaseFamily (E : Set CoordinatePoint) (q : RectangleCode)
    (A : Set (LineData×LineData)) : Prop :=
  MeasurableSet A ∧ 0<(volume : Measure (LineData×LineData)) A ∧
    (q.1.1 : ℝ)<q.1.2 ∧
      ∀pair : LineData×LineData,pair∈A →
        discriminant pair.1 pair.2≠0 ∧
          IsAERay (outerCut E pair.1) ∧ IsAERay (outerCut E pair.2) ∧
            (∀t : ℝ,t∈Icc (q.1.1 : ℝ) q.1.2 → denominator (pair,t)≠0) ∧
              ∀ᵐ z : ℝ×ℝ ∂rectangleMeasure q,
                phi pair z.1 z.2∈phasePick E q.2.1

theorem exists_positive_phase_family_of_ae_rectangles
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hrect : ∀ᵐ pair : LineData×LineData ∂volume,PhaseRectangle E pair) :
    ∃q : RectangleCode,∃A : Set (LineData×LineData),PositivePhaseFamily E q A := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure LineData) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Horizontal)
  letI : IsAddHaarMeasure (volume : Measure (LineData×LineData)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure LineData) (volume : Measure LineData)
  obtain ⟨N,hbadN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hrect)
  let G : Set (LineData×LineData) := Nᶜ
  have hGm : MeasurableSet G := hNm.compl
  have hGae : ∀ᵐ pair : LineData×LineData ∂volume,pair∈G :=
    measure_eq_zero_iff_ae_notMem.mp hN0
  have hGrect : ∀pair : LineData×LineData,pair∈G → PhaseRectangle E pair := by
    intro pair hp
    by_contra hn
    exact hp (hbadN hn)
  have hcover : ∀ᵐ pair : LineData×LineData ∂volume,
      ∃q : RectangleCode,pair∈codedPairFamily E q∩G := by
    filter_upwards [hrect,hGae] with pair hp hg
    obtain ⟨q,hq⟩ := phaseRectangle_mem_some_coded_family E pair hp
    exact ⟨q,hq,hg⟩
  obtain ⟨q,hqpos⟩ := exists_positive_measure_member
    (volume : Measure (LineData×LineData)) (fun q => codedPairFamily E q∩G) hcover
  let A : Set (LineData×LineData) := codedPairFamily E q∩G
  have hAm : MeasurableSet A := (measurableSet_codedPairFamily E hE q).inter hGm
  have hApos : 0<(volume : Measure (LineData×LineData)) A := hqpos
  have hAne : A.Nonempty := by
    by_contra hn
    have he : A=∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he,measure_empty] at hApos
    exact (lt_irrefl _ hApos)
  obtain ⟨pair0,hpair0⟩ := hAne
  have hab : (q.1.1 : ℝ)<q.1.2 := hpair0.1.1
  refine ⟨q,A,hAm,hApos,hab,?_⟩
  intro pair hp
  have hf := hp.1
  have hr := hGrect pair hp.2
  refine ⟨hf.2.1,hr.2.1,hr.2.2.1,?_,?_⟩
  · exact denominator_ne_on_Icc_of_endpoint_product pair _ _ hf.2.2.1
  · exact ae_iff.mpr hf.2.2.2

theorem exists_positive_phase_family_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    ∃q : RectangleCode,∃A : Set (LineData×LineData),PositivePhaseFamily E q A :=
  exists_positive_phase_family_of_ae_rectangles E hE (ae_phaseRectangle E hE hpg)

/-- Every external premise is the actual measurable-set and universal
ordered-time zero-box-defect premise; no family-mass premise remains. -/
theorem exists_positive_phase_family_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(t : ℝ×(ℝ×ℝ)),
      t.1<t.2.1 → t.2.1<t.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v t=0) :
    ∃q : RectangleCode,∃A : Set (LineData×LineData),PositivePhaseFamily E q A :=
  exists_positive_phase_family_of_ae_rectangles E hE
    (ae_phaseRectangle_of_zero_box_defects E hE hzero)

end RicciVerification.H3IncidencePhaseUniformization
end

#print axioms RicciVerification.H3IncidencePhaseUniformization.RectangleCode
#print axioms RicciVerification.H3IncidencePhaseUniformization.rectangleMeasure
#print axioms RicciVerification.H3IncidencePhaseUniformization.measurable_joint_phi
#print axioms RicciVerification.H3IncidencePhaseUniformization.surfaceErrorMass
#print axioms RicciVerification.H3IncidencePhaseUniformization.measurable_surfaceErrorMass
#print axioms RicciVerification.H3IncidencePhaseUniformization.codedPairFamily
#print axioms RicciVerification.H3IncidencePhaseUniformization.measurableSet_codedPairFamily
#print axioms RicciVerification.H3IncidencePhaseUniformization.denominator_ne_on_Icc_of_endpoint_product
#print axioms RicciVerification.H3IncidencePhaseUniformization.rational_subinterval_with_positive_denominator_product
#print axioms RicciVerification.H3IncidencePhaseUniformization.phaseRectangle_mem_some_coded_family
#print axioms RicciVerification.H3IncidencePhaseUniformization.exists_positive_measure_member
#print axioms RicciVerification.H3IncidencePhaseUniformization.PositivePhaseFamily
#print axioms RicciVerification.H3IncidencePhaseUniformization.exists_positive_phase_family_of_ae_rectangles
#print axioms RicciVerification.H3IncidencePhaseUniformization.exists_positive_phase_family_of_pointedGood
#print axioms RicciVerification.H3IncidencePhaseUniformization.exists_positive_phase_family_of_zero_box_defects
