module

public import RicciVerification.H3LineWitnessTransfer
public import RicciVerification.EssentialPhaseTransport
import Mathlib.Tactic.Linarith

/-! Nearby-line mass from an ACTUAL ambient essential phase.

Primary Codex AI authored these proofs. The full actual line-evaluation
submersion, previously derived by the mathematical_review AI, pulls back
measurable ambient null errors through the separately attributed generic
SubmersionNullPreimage theorem. Canonical product Fubini then pays AE line
sections. Continuity of the actual line family supplies ONE open line/time
product inside a phase-full open ambient set. The time window is shrunk
strictly inside any requested (a,b) containing the reference time.

No every-fixed-line or every-fixed-base null-pullback statement is assumed.
The final theorem's premise is the genuine restricted-support definition of
ambient phaseInterior. Its null neighborhood is derived by the existing
EssentialPhaseTransport characterization. No horizontal monotonicity, phase
coverage or classification hypothesis is hidden here. These are local mass
inputs for the boundary-line propagation step of corrected CK v2; they are
not the full classification or NY estimate.

Canonical support/open-neighborhood, product Fubini, restricted measure,
interval volume and topology APIs retain their pinned Mathlib Apache 2.0
notices and credits, including Jon Bannon, Jireh Loreaux, Floris van Doorn,
Johannes Hoelzl, Mario Carneiro and original contributors. All imported
owned authorship remains recorded in those source files. AI source review
and native proof acceptance are separate records; no human review is claimed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace RicciVerification.H3OpenPhaseLineMass
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3IncidenceFamilySubmersion
  H3IncidencePhaseRectangles EssentialPhase

/-- Actual line evaluation pulls back null ambient errors JOINTLY before
Fubini selects almost every line and almost every physical line time. -/
theorem ae_lines_ae_time_avoids_null
    (N : Set CoordinatePoint) (hN : MeasurableSet N)
    (hN0 : (volume : Measure CoordinatePoint) N=0) :
    ∀ᵐ l : LineData ∂volume,∀ᵐ t : ℝ ∂volume,linePoint l t∉N := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure LineData) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Horizontal)
  letI : IsAddHaarMeasure (volume : Measure CoordinatePoint) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Horizontal) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure (LineData×ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure LineData) (volume : Measure ℝ)
  have hpull := SubmersionNullPreimage.null_pullback_of_strict_submersion
    (volume : Measure (LineData×ℝ)) (volume : Measure CoordinatePoint)
    Set.univ (fun q _ => lineEvaluation_strict_submersion q) N hN hN0
  have hzero : (volume : Measure (LineData×ℝ)) (lineEvaluation ⁻¹' N)=0 := by
    simpa only [Set.univ_inter] using hpull
  have hjoint : ∀ᵐ q : LineData×ℝ ∂volume,lineEvaluation q∉N :=
    measure_eq_zero_iff_ae_notMem.mp hzero
  exact Measure.ae_ae_of_ae_prod hjoint

/-- Strictly nested physical-time windows with positive phase mass on AE
nearby lines, derived from a phase-full open ambient set. -/
theorem exists_nearby_line_mass_of_open_null_error
    (F U : Set CoordinatePoint) (hF : MeasurableSet F) (hU : IsOpen U)
    (hnull : (volume : Measure CoordinatePoint) (U\F)=0)
    (l : LineData) (t a b : ℝ) (hq : linePoint l t∈U) (hat : a<t) (htb : t<b) :
    ∃(W : Set LineData)(lo hi : ℝ),IsOpen W ∧ l∈W ∧
      a<lo ∧ lo<t ∧ t<hi ∧ hi<b ∧
        ∀ᵐ k : LineData ∂(volume : Measure LineData).restrict W,
          0<(volume : Measure ℝ) (Ioo lo hi∩outerCut F k) := by
  have hopen : IsOpen (lineEvaluation ⁻¹' U) :=
    hU.preimage contDiff_lineEvaluation.continuous
  obtain ⟨W,J,hWo,hJo,hlW,htJ,hprod⟩ :=
    isOpen_prod_iff.mp hopen l t hq
  obtain ⟨c,d,htcd,hsmall⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hJo.inter isOpen_Ioo).mem_nhds ⟨htJ,hat,htb⟩)
  let lo : ℝ := (c+t)/2
  let hi : ℝ := (t+d)/2
  have hlo : lo∈Ioo c d := by
    dsimp only [lo]
    constructor <;> linarith only [htcd.1,htcd.2]
  have hhi : hi∈Ioo c d := by
    dsimp only [hi]
    constructor <;> linarith only [htcd.1,htcd.2]
  have hlot : lo<t := by dsimp only [lo];linarith only [htcd.1]
  have hthi : t<hi := by dsimp only [hi];linarith only [htcd.2]
  have hIJ : Ioo lo hi⊆J := by
    intro n hn
    exact (hsmall ⟨hlo.1.trans hn.1,hn.2.trans hhi.2⟩).1
  refine ⟨W,lo,hi,hWo,hlW,(hsmall hlo).2.1,hlot,hthi,(hsmall hhi).2.2,?_⟩
  apply (ae_restrict_iff' hWo.measurableSet).mpr
  filter_upwards [ae_lines_ae_time_avoids_null (U\F)
    (hU.measurableSet.diff hF) hnull] with k hk
  intro hkW
  have hgood : ∀ᵐ n : ℝ ∂volume,n∈Ioo lo hi → linePoint k n∈F := by
    filter_upwards [hk] with n hn
    intro hnI
    by_contra hnF
    have hpt := hprod (show (k,n)∈W×ˢJ from ⟨hkW,hIJ hnI⟩)
    change linePoint k n∈U at hpt
    exact hn ⟨hpt,hnF⟩
  have heq : Ioo lo hi∩outerCut F k=ᵐ[(volume : Measure ℝ)] Ioo lo hi := by
    filter_upwards [hgood] with n hn
    constructor
    · exact And.left
    · intro hnI
      exact ⟨hnI,hn hnI⟩
  rw [measure_congr heq,Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (hlot.trans hthi))

/-- No ambient null-neighborhood premise remains: actual essential interior
supplies it, with arbitrary prescribed strict time margins retained. -/
theorem exists_nearby_line_mass_of_phaseInterior
    (F : Set CoordinatePoint) (hF : MeasurableSet F)
    (l : LineData) (t a b : ℝ)
    (hq : linePoint l t∈phaseInterior (volume : Measure CoordinatePoint) F)
    (hat : a<t) (htb : t<b) :
    ∃(W : Set LineData)(lo hi : ℝ),IsOpen W ∧ l∈W ∧
      a<lo ∧ lo<t ∧ t<hi ∧ hi<b ∧
        ∀ᵐ k : LineData ∂(volume : Measure LineData).restrict W,
          0<(volume : Measure ℝ) (Ioo lo hi∩outerCut F k) := by
  obtain ⟨U,hU,hqU,hnull⟩ :=
    (EssentialPhaseTransport.mem_phaseInterior_iff_exists_open_sdiff_null
      (volume : Measure CoordinatePoint) F (linePoint l t)).mp hq
  exact exists_nearby_line_mass_of_open_null_error F U hF hU hnull l t a b hqU hat htb

end
end RicciVerification.H3OpenPhaseLineMass

#print axioms RicciVerification.H3OpenPhaseLineMass.ae_lines_ae_time_avoids_null
#print axioms RicciVerification.H3OpenPhaseLineMass.exists_nearby_line_mass_of_open_null_error
#print axioms RicciVerification.H3OpenPhaseLineMass.exists_nearby_line_mass_of_phaseInterior
