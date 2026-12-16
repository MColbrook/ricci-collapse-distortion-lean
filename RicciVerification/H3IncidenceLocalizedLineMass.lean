module

public import RicciVerification.H3IncidencePhaseUniformization
public import RicciVerification.H3TransverseIncidenceIntersection
public import RicciVerification.LocalizedSurfaceLineMass
import Mathlib.Tactic.Linarith

/-! Actual localized CK incidence line witnesses.

Primary Codex AI authored this assembly. It reuses the source_inventory AI's
countable rational phase-family uniformization, mathematical_review AI's
ruled-surface and total-family ranks, lean_reuse_review AI's actual transverse
equivalence, and the separately attributed generic localized mass proof.
Their imported bodies and provenance are not independently rederived here.

The selected parameter belongs to BOTH the actual measurable positive family
and its restricted-measure support. A time in its rational interval and a
bridge parameter in its actual positive/negative window avoid every surface
pole and both singular bridge parameters. The actual geometric derivative
equivalence and the two actual full family ranks discharge ALL geometric
inputs to the localized theorem. Surface error for ambient E or its complement
is obtained by the actual identity between product restrictions and restriction
to the product rectangle. No surface or line mass is assumed in the final
ordered-zero-box-defect wrapper.

The conclusion supplies positive selected-phase mass on almost every line in
an open neighborhood of the actual transverse line, separately for EVERY open
spatial neighborhood of the actual surface point. It retains the chosen phase,
family, pair and point before that spatial-neighborhood quantifier. It does
not assert simultaneous AE lines for uncountably many neighborhoods, fixed-base
point/direction AE, phase coverage, ambient convexity, classification or NY.

Canonical support, positive AE point selection and restriction/product measure
APIs retain the pinned Mathlib Apache 2.0 notices of Jon Bannon, Jireh Loreaux,
Johannes Hoelzl, Mario Carneiro, Floris van Doorn and original contributors.
The actual incidence motivation is CK arXiv:0907.3295v2, Lemmas 5.7 and 5.10.
Reviews of this source, if any, are identified separately as AI reviews.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3IncidenceLocalizedLineMass
noncomputable section
open H3TwoLeg H3HorizontalIncidenceChart H3IncidenceRuledSurface
  H3IncidencePhaseRectangles H3IncidencePhaseUniformization
  H3IncidenceFamilySubmersion H3TransverseIncidenceIntersection

/-- The actual common surface-coordinate rectangle is open. -/
theorem isOpen_phaseRectangle (q : RectangleCode) :
    IsOpen (Ioo (q.1.1 : ℝ) q.1.2 ×ˢ bridgeWindow q.2.1 q.2.2) := by
  apply isOpen_Ioo.prod
  unfold bridgeWindow
  split <;> exact isOpen_Ioo

/-- Convert the actual product-restricted phase fullness to its exact null
surface-error statement on the common two-dimensional rectangle. -/
theorem surface_error_null_of_phase_family
    (E : Set CoordinatePoint) (q : RectangleCode) (A : Set PairData)
    (hF : PositivePhaseFamily E q A) (pair : PairData) (hp : pair∈A) :
    (volume : Measure Horizontal)
      ((Ioo (q.1.1 : ℝ) q.1.2 ×ˢ bridgeWindow q.2.1 q.2.2)\
        {m : Horizontal | surfaceEvaluation (pair,m)∈phasePick E q.2.1})=0 := by
  have hAE := (hF.2.2.2 pair hp).2.2.2.2
  change ∀ᵐ z : ℝ×ℝ ∂(volume.restrict (Ioo (q.1.1 : ℝ) q.1.2)).prod
      (volume.restrict (bridgeWindow q.2.1 q.2.2)),
        phi pair z.1 z.2∈phasePick E q.2.1 at hAE
  rw [Measure.prod_restrict] at hAE
  have hgood := (ae_restrict_iff' (isOpen_phaseRectangle q).measurableSet).mp hAE
  apply measure_mono_null ?_ (ae_iff.mp hgood)
  intro m hm
  exact not_imp.mpr ⟨hm.1,hm.2⟩

/-- All geometric and surface-error inputs are paid by the actual incidence
formulas and supported phase family. The requested open O is arbitrary. -/
theorem positive_local_line_mass_of_phase_family
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (q : RectangleCode) (A : Set PairData) (hF : PositivePhaseFamily E q A)
    (pair : PairData) (hp : pair∈A)
    (hsupp : pair∈((volume : Measure PairData).restrict A).support)
    (t lambda : ℝ) (ht : t∈Ioo (q.1.1 : ℝ) q.1.2)
    (hlambda : lambda∈bridgeWindow q.2.1 q.2.2)
    (O : Set CoordinatePoint) (hOo : IsOpen O) (hqO : phi pair t lambda∈O) :
    ∃UB : Set LineData,IsOpen UB ∧ transverseLine pair t lambda∈UB ∧
      ∀ᵐ b ∂((volume : Measure LineData).restrict UB),
        0<(volume : Measure ℝ) {n : ℝ | linePoint b n∈phasePick E q.2.1∩O} := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure LineData) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Horizontal)
  letI : IsAddHaarMeasure (volume : Measure PairData) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure LineData) (volume : Measure LineData)
  have hdata := hF.2.2.2 pair hp
  have hD : discriminant pair.1 pair.2≠0 := hdata.1
  have hd : denominator (pair,t)≠0 := hdata.2.2.2.1 t ⟨ht.1.le,ht.2.le⟩
  have hsing : lambda≠0 ∧ lambda≠1 := by
    by_cases he : q.2.1=q.2.2
    · have hh := (bridgeWindow_spec q.2.1 q.2.2).2.1 he hlambda
      constructor <;> linarith only [hh.1,hh.2]
    · have hh := (bridgeWindow_spec q.2.1 q.2.2).2.2 he hlambda
      constructor <;> linarith only [hh.1,hh.2]
  have hEm : MeasurableSet (phasePick E q.2.1) := by
    unfold phasePick
    split <;> first | exact hE | exact hE.compl
  have hΦm : Measurable surfaceEvaluation := measurable_joint_phi
  have hγm : Measurable lineEvaluation := contDiff_lineEvaluation.continuous.measurable
  have hγ : ContDiffAt ℝ 1 lineEvaluation
      (transverseLine pair t lambda,transverseTime pair t lambda) :=
    contDiff_lineEvaluation.contDiffAt.of_le (by simp)
  have hγsurj : Function.Surjective (fderiv ℝ lineEvaluation
      (transverseLine pair t lambda,transverseTime pair t lambda)) :=
    LinearMap.range_eq_top.mp
      (lineDerivative_range (transverseLine pair t lambda,transverseTime pair t lambda))
  exact LocalizedSurfaceLineMass.exists_open_positive_local_line_mass
    volume volume volume surfaceEvaluation lineEvaluation hΦm hγm
    pair (transverseLine pair t lambda) (t,lambda) (transverseTime pair t lambda)
    (transverseLine_point pair t lambda).symm
    (contDiffAt_surfaceEvaluation pair t lambda hd) hγ
    (surfaceEvaluation_derivative_surjective pair t lambda hd) hγsurj
    (intersectionDerivativeEquiv pair t lambda hD hd hsing.1 hsing.2)
    (intersectionDerivativeEquiv_difference pair t lambda hD hd hsing.1 hsing.2)
    A hF.1 hsupp
    (Ioo (q.1.1 : ℝ) q.1.2 ×ˢ bridgeWindow q.2.1 q.2.2)
    (isOpen_phaseRectangle q) ⟨ht,hlambda⟩ (phasePick E q.2.1) hEm
    (surface_error_null_of_phase_family E q A hF) O hOo hqO

/-- All witnesses precede the arbitrary open spatial neighborhood. The AE line
exception may depend on O, exactly as the localized theorem states. -/
def LocalizedPhaseWitness (E : Set CoordinatePoint) (q : RectangleCode)
    (A : Set PairData) (pair : PairData) (t lambda : ℝ) : Prop :=
  PositivePhaseFamily E q A ∧ pair∈A ∧
    pair∈((volume : Measure PairData).restrict A).support ∧
      t∈Ioo (q.1.1 : ℝ) q.1.2 ∧ lambda∈bridgeWindow q.2.1 q.2.2 ∧
        ∀O : Set CoordinatePoint,IsOpen O → phi pair t lambda∈O →
          ∃UB : Set LineData,IsOpen UB ∧ transverseLine pair t lambda∈UB ∧
            ∀ᵐ b ∂((volume : Measure LineData).restrict UB),
              0<(volume : Measure ℝ) {n : ℝ | linePoint b n∈phasePick E q.2.1∩O}

theorem exists_localized_witness_of_positive_phase_family
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (q : RectangleCode) (A : Set PairData) (hF : PositivePhaseFamily E q A) :
    ∃(pair : PairData)(t lambda : ℝ),LocalizedPhaseWitness E q A pair t lambda := by
  have hsupport : ∀ᵐ pair : PairData ∂((volume : Measure PairData).restrict A),
      pair∈((volume : Measure PairData).restrict A).support := Measure.support_mem_ae
  obtain ⟨pair,hp,hs⟩ := exists_mem_of_measure_ne_zero_of_ae hF.2.1.ne' hsupport
  let t : ℝ := ((q.1.1 : ℝ)+(q.1.2 : ℝ))/2
  have ht : t∈Ioo (q.1.1 : ℝ) q.1.2 := by
    dsimp only [t]
    constructor <;> linarith only [hF.2.2.1]
  obtain ⟨lambda,hlambda⟩ := (bridgeWindow_spec q.2.1 q.2.2).1
  refine ⟨pair,t,lambda,hF,hp,hs,ht,hlambda,?_⟩
  exact fun O hOo hqO =>
    positive_local_line_mass_of_phase_family E hE q A hF pair hp hs t lambda
      ht hlambda O hOo hqO

theorem exists_localized_witness_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    ∃(q : RectangleCode)(A : Set PairData)(pair : PairData)(t lambda : ℝ),
      LocalizedPhaseWitness E q A pair t lambda := by
  obtain ⟨q,A,hF⟩ := exists_positive_phase_family_of_pointedGood E hE hpg
  obtain ⟨pair,t,lambda,h⟩ := exists_localized_witness_of_positive_phase_family E hE q A hF
  exact ⟨q,A,pair,t,lambda,h⟩

/-- The final hypotheses are the actual measurable set and all ordered-time
zero box defects, with no presumed positive family, chart, rank or line mass. -/
theorem exists_localized_witness_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(s : ℝ×(ℝ×ℝ)),
      s.1<s.2.1 → s.2.1<s.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v s=0) :
    ∃(q : RectangleCode)(A : Set PairData)(pair : PairData)(t lambda : ℝ),
      LocalizedPhaseWitness E q A pair t lambda := by
  obtain ⟨q,A,hF⟩ := exists_positive_phase_family_of_zero_box_defects E hE hzero
  obtain ⟨pair,t,lambda,h⟩ := exists_localized_witness_of_positive_phase_family E hE q A hF
  exact ⟨q,A,pair,t,lambda,h⟩

end
end RicciVerification.H3IncidenceLocalizedLineMass

#print axioms RicciVerification.H3IncidenceLocalizedLineMass.isOpen_phaseRectangle
#print axioms RicciVerification.H3IncidenceLocalizedLineMass.surface_error_null_of_phase_family
#print axioms RicciVerification.H3IncidenceLocalizedLineMass.positive_local_line_mass_of_phase_family
#print axioms RicciVerification.H3IncidenceLocalizedLineMass.LocalizedPhaseWitness
#print axioms RicciVerification.H3IncidenceLocalizedLineMass.exists_localized_witness_of_positive_phase_family
#print axioms RicciVerification.H3IncidenceLocalizedLineMass.exists_localized_witness_of_pointedGood
#print axioms RicciVerification.H3IncidenceLocalizedLineMass.exists_localized_witness_of_zero_box_defects
