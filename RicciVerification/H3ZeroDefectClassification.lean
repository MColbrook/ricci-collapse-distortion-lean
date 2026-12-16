module

public import RicciVerification.H3BoundaryLineStructure
public import RicciVerification.H3ProperSaturationLineDichotomy
public import RicciVerification.EssentialBoundaryHyperplaneClassification
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Actual H3 AE halfspace classification from universal zero box defects.

Author: source_inventory Codex AI, exclusively authorized to author this NEW
source-only assembly. Prior participation includes CK research/upstream reviews
and separate real/phase/transport/X-chart/pointed-flag/positive-family/saturation
drafts. The author is excluded from independent review of these new bodies.
No Lean, native proof check, SSH, native log, kernel or Comparator was run here.

The primary Codex agent supplied the actual boundary-line structure and the
assembly architecture. Mathematical_review supplied the actual half/quarter
turns, line-plane containment and proper-saturation incidence/affine-constraint
derivations. Lean_reuse_review supplied the generic essential-boundary
hyperplane/Haar classifier, adapting the earlier separately credited phase-error
argument. Canonical Haar, product, support, homeomorphism, Borel/AE transport,
finite-dimensional and connected-halfspace APIs retain their pinned Apache 2.0
notices and original contributors' credits in the actual imported sources.

The ONLY final inputs are measurable E in actual scalar H3 product coordinates
and the explicitly written universal zero-defect premise: all rank-one
horizontal directions, all finite boxes and all strictly ordered REAL times.
No properness, line incidence, union-of-lines, boundary-plane containment,
phase coverage/convexity, separating functional or AE classification is assumed.

Actual endpoint inequality first gives v nonzero and distinct times, so the
proved boundary-line closure supplies the EXACT saturation predicate required
by the canonical/skew-line and incidence suppliers. The actual union-of-lines
witness includes its time-zero point. Properness and the nonzero symmetric
affine functional are then derived from the original pointed/zero premise.

The genuine homeomorphism sigma((x,y),z)=((x,y),z-x*y/2), with plus-sign inverse,
is built and its MP in BOTH directions reuses the actual vertical-shear proofs.
The ACTUAL essential boundary of sigma''E is transported, not assumed to equal
a geometric plane. Its derived containment in one nonzero functional level set
is exactly the generic Haar classifier's input. The source product-Haar
instances are constructed locally. That supplier derives nullity, AE phase
coverage/agreement and its four empty/full/halfspace cases.

AE equalities are pulled back through actual MP sigma. The final halfspace is
therefore {p | c < f(p.xy,p.z-p.x*p.y/2)}. The central coefficient of f may be
nonzero: no ordinary RAW-z convexity or raw affine-halfspace claim is made.
The negative orientation is normalized by replacing f,c with -f,-c.

This closes the stated H3 universal-zero-defect classifier only. It is not a
classification of arbitrary higher-rank Heisenberg cuts, a corona/local-profile
estimate, the NY endpoint, a metric/CC identification or the whole paper.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option Elab.async false
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace RicciVerification.H3ZeroDefectClassification
noncomputable section
open H3TwoLeg EssentialPhase
attribute [local instance] Classical.propDecidable

def symmetricHomeomorph : CoordinatePoint ≃ₜ CoordinatePoint where
  toFun := H3BoundaryLineRigidity.toOldSymmetric
  invFun := H3BoundaryLineRigidity.fromOldSymmetric
  left_inv := by
    intro p
    ext <;> dsimp only [H3BoundaryLineRigidity.toOldSymmetric,
      H3BoundaryLineRigidity.fromOldSymmetric] <;> ring
  right_inv := by
    intro p
    ext <;> dsimp only [H3BoundaryLineRigidity.toOldSymmetric,
      H3BoundaryLineRigidity.fromOldSymmetric] <;> ring
  continuous_toFun := by
    unfold H3BoundaryLineRigidity.toOldSymmetric
    fun_prop
  continuous_invFun := by
    unfold H3BoundaryLineRigidity.fromOldSymmetric
    fun_prop

theorem symmetricHomeomorph_apply (p : CoordinatePoint) :
    symmetricHomeomorph p=(p.1,p.2-p.1.1*p.1.2/2) := rfl

theorem symmetricHomeomorph_symm_apply (p : CoordinatePoint) :
    symmetricHomeomorph.symm p=(p.1,p.2+p.1.1*p.1.2/2) := rfl

theorem symmetricHomeomorph_eq_planeSymmetric (p : CoordinatePoint) :
    symmetricHomeomorph p=H3HorizontalLinePlaneContainment.symmetricPoint p := rfl

theorem symmetricHomeomorph_measurePreserving :
    MeasurePreserving symmetricHomeomorph
      (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) :=
  H3BoundaryLineRigidity.toOldSymmetric_measurePreserving

theorem symmetricHomeomorph_symm_measurePreserving :
    MeasurePreserving symmetricHomeomorph.symm
      (volume : Measure CoordinatePoint) (volume : Measure CoordinatePoint) :=
  H3BoundaryLineRigidity.fromOldSymmetric_measurePreserving

def symmetricImage (E : Set CoordinatePoint) : Set CoordinatePoint :=
  symmetricHomeomorph '' E

theorem symmetricImage_eq_preimage (E : Set CoordinatePoint) :
    symmetricImage E=symmetricHomeomorph.symm ⁻¹' E := by
  ext q
  constructor
  · rintro ⟨p,hp,he⟩
    change symmetricHomeomorph.symm q∈E
    rw [←he,symmetricHomeomorph.symm_apply_apply]
    exact hp
  · intro hq
    exact ⟨symmetricHomeomorph.symm q,hq,symmetricHomeomorph.apply_symm_apply q⟩

theorem symmetricImage_compl (E : Set CoordinatePoint) :
    symmetricImage Eᶜ=(symmetricImage E)ᶜ :=
  symmetricHomeomorph.image_compl E

theorem measurableSet_symmetricImage (E : Set CoordinatePoint) (hE : MeasurableSet E) :
    MeasurableSet (symmetricImage E) := by
  rw [symmetricImage_eq_preimage]
  exact hE.preimage symmetricHomeomorph.symm.continuous_toFun.measurable

theorem mem_symmetricImage_apply_iff (E : Set CoordinatePoint) (p : CoordinatePoint) :
    symmetricHomeomorph p∈symmetricImage E ↔ p∈E := by
  constructor
  · rintro ⟨q,hq,he⟩
    exact symmetricHomeomorph.injective he ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem phaseInterior_symmetricImage (E : Set CoordinatePoint) :
    phaseInterior (volume : Measure CoordinatePoint) (symmetricImage E)=
      symmetricHomeomorph '' phaseInterior (volume : Measure CoordinatePoint) E :=
  EssentialPhaseTransport.phaseInterior_image symmetricHomeomorph volume volume
    symmetricHomeomorph_measurePreserving symmetricHomeomorph_symm_measurePreserving E

theorem mem_phaseInterior_symmetricImage (E : Set CoordinatePoint) (p : CoordinatePoint) :
    symmetricHomeomorph p∈phaseInterior (volume : Measure CoordinatePoint) (symmetricImage E) ↔
      p∈phaseInterior (volume : Measure CoordinatePoint) E := by
  rw [phaseInterior_symmetricImage]
  constructor
  · rintro ⟨q,hq,he⟩
    exact symmetricHomeomorph.injective he ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

theorem mem_phaseSupport_symmetricImage (E : Set CoordinatePoint) (p : CoordinatePoint) :
    symmetricHomeomorph p∈phaseSupport (volume : Measure CoordinatePoint) (symmetricImage E) ↔
      p∈phaseSupport (volume : Measure CoordinatePoint) E := by
  simp only [H3HalfTurnPhaseForcing.support_eq_compl_phaseInterior_compl,
    ←symmetricImage_compl]
  exact not_congr (mem_phaseInterior_symmetricImage Eᶜ p)

theorem mem_phaseBoundary_symmetricImage (E : Set CoordinatePoint) (p : CoordinatePoint) :
    symmetricHomeomorph p∈phaseBoundary (volume : Measure CoordinatePoint) (symmetricImage E) ↔
      p∈phaseBoundary (volume : Measure CoordinatePoint) E := by
  unfold phaseBoundary
  simp only [Set.mem_inter_iff,←symmetricImage_compl,mem_phaseSupport_symmetricImage]

theorem phaseBoundary_symmetricImage (E : Set CoordinatePoint) :
    phaseBoundary (volume : Measure CoordinatePoint) (symmetricImage E)=
      symmetricHomeomorph '' phaseBoundary (volume : Measure CoordinatePoint) E := by
  ext q
  constructor
  · intro hq
    refine ⟨symmetricHomeomorph.symm q,?_,symmetricHomeomorph.apply_symm_apply q⟩
    apply (mem_phaseBoundary_symmetricImage E (symmetricHomeomorph.symm q)).mp
    simpa only [symmetricHomeomorph.apply_symm_apply] using hq
  · rintro ⟨p,hp,rfl⟩
    exact (mem_phaseBoundary_symmetricImage E p).mpr hp

/-- The exact actual-point-distinct saturation adapter, with v and time
nondegeneracy proved rather than supplied as new hypotheses. -/
theorem boundary_saturated_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    H3CanonicalSkewSaturation.HorizontalLineSaturated
      (phaseBoundary (volume : Measure CoordinatePoint) E) := by
  intro p v s t hne hs ht u
  have hv : v≠0 := by
    intro hz
    have hs0 : H3CoordinateIdentification.rightFlow v s p=p := by
      rw [hz]
      exact H3CanonicalSkewSaturation.flow_zero_direction s p
    have ht0 : H3CoordinateIdentification.rightFlow v t p=p := by
      rw [hz]
      exact H3CanonicalSkewSaturation.flow_zero_direction t p
    exact hne (hs0.trans ht0.symm)
  have hst : s≠t := by
    intro he
    exact hne (congrArg (fun r : ℝ => H3CoordinateIdentification.rightFlow v r p) he)
  exact H3BoundaryLineStructure.boundary_line_closed_of_pointedGood
    E hE hpg p v hv s t hst hs ht u

theorem boundary_union_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    H3HorizontalLinePlaneContainment.IsUnionOfContainedHorizontalLines
      (phaseBoundary (volume : Measure CoordinatePoint) E) := by
  intro x hx
  obtain ⟨v,hv,hall⟩ :=
    H3BoundaryLineStructure.boundary_union_lines_of_pointedGood E hE hpg x hx
  refine ⟨x,v,hv,?_,?_⟩
  · exact ⟨0,H3TwoLegPhaseForcing.rightFlow_zero v x⟩
  · rintro z ⟨t,rfl⟩
    exact hall t

/-- Actual properness, saturation and union of lines discharge every geometric
input to the nonzero symmetric affine-constraint supplier. -/
theorem boundary_symmetric_constraint_of_pointedGood
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hpg : ∀v : Horizontal,∀ᵐ p : CoordinatePoint ∂volume,
      H3CoordinateIdentification.pointedGood E v p) :
    ∃(f : CoordinatePoint→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
      phaseBoundary (volume : Measure CoordinatePoint) E⊆
        {p : CoordinatePoint | f (symmetricHomeomorph p)=c} := by
  obtain ⟨f,c,hf,hsub⟩ :=
    H3ProperSaturationLineDichotomy.proper_saturated_union_has_symmetric_affine_constraint
      (phaseBoundary (volume : Measure CoordinatePoint) E)
      (H3BoundaryLineStructure.boundary_proper_of_pointedGood E hE hpg)
      (boundary_saturated_of_pointedGood E hE hpg)
      (boundary_union_of_pointedGood E hE hpg)
  refine ⟨f,c,hf,?_⟩
  intro p hp
  simpa only [symmetricHomeomorph_eq_planeSymmetric] using hsub hp

/-- No plane or functional premise: the ACTUAL image boundary is derived to lie
in a nonzero functional plane from the original universal zero defects. -/
theorem image_boundary_constraint_of_zero_box_defects
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(s : ℝ×(ℝ×ℝ)),
      s.1<s.2.1 → s.2.1<s.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v s=0) :
    ∃(f : CoordinatePoint→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
      phaseBoundary (volume : Measure CoordinatePoint) (symmetricImage E)⊆
        {q : CoordinatePoint | f q=c} := by
  have hpg := H3SupportedLinePhasePropagation.ae_pointedGood_of_zero_box_defects E hE hzero
  obtain ⟨f,c,hf,hsub⟩ := boundary_symmetric_constraint_of_pointedGood E hE hpg
  refine ⟨f,c,hf,?_⟩
  intro q hq
  rw [phaseBoundary_symmetricImage] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  exact hsub hp

/-- Pullback of the classification AE equality uses ACTUAL MP sigma.
No globally integrable characteristic function or pointwise AE inverse is used. -/
theorem ae_raw_of_symmetricImage_ae (E S : Set CoordinatePoint)
    (h : symmetricImage E =ᵐ[(volume : Measure CoordinatePoint)] S) :
    E =ᵐ[(volume : Measure CoordinatePoint)] symmetricHomeomorph ⁻¹' S := by
  have hpull := EssentialPhaseTransport.ae_comp_of_measurePreserving
    symmetricHomeomorph_measurePreserving h
  filter_upwards [hpull] with p hp
  constructor
  · intro hpE
    exact hp.mp ((mem_symmetricImage_apply_iff E p).mpr hpE)
  · intro hpS
    exact (mem_symmetricImage_apply_iff E p).mp (hp.mpr hpS)

/-- Full H3 classifier at the explicit universal-zero-defect premise. The
nonzero functional is DERIVED; the two orientations retain the same f and c. -/
theorem ae_empty_univ_or_symmetric_strict_halfspace
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(s : ℝ×(ℝ×ℝ)),
      s.1<s.2.1 → s.2.1<s.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v s=0) :
    E =ᵐ[(volume : Measure CoordinatePoint)] (∅ : Set CoordinatePoint) ∨
      E =ᵐ[(volume : Measure CoordinatePoint)] (univ : Set CoordinatePoint) ∨
        ∃(f : CoordinatePoint→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
          (E =ᵐ[(volume : Measure CoordinatePoint)]
              {p : CoordinatePoint | f (symmetricHomeomorph p)<c} ∨
            E =ᵐ[(volume : Measure CoordinatePoint)]
              {p : CoordinatePoint | c<f (symmetricHomeomorph p)}) := by
  letI : IsAddHaarMeasure (volume : Measure Horizontal) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  letI : IsAddHaarMeasure (volume : Measure CoordinatePoint) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Horizontal) (volume : Measure ℝ)
  obtain ⟨f,c,hf,hboundary⟩ := image_boundary_constraint_of_zero_box_defects E hE hzero
  have hclassification :=
    EssentialBoundaryHyperplaneClassification.ae_empty_univ_or_strict_halfspace_of_phaseBoundary_subset
      (volume : Measure CoordinatePoint) (symmetricImage E)
      (measurableSet_symmetricImage E hE) f hf c hboundary
  rcases hclassification with hEmpty | hFull | hBelow | hAbove
  · left
    simpa only [Set.preimage_empty] using ae_raw_of_symmetricImage_ae E ∅ hEmpty
  · right
    left
    simpa only [Set.preimage_univ] using ae_raw_of_symmetricImage_ae E univ hFull
  · right
    right
    exact ⟨f,c,hf,Or.inl (ae_raw_of_symmetricImage_ae E {q : CoordinatePoint | f q<c} hBelow)⟩
  · right
    right
    exact ⟨f,c,hf,Or.inr (ae_raw_of_symmetricImage_ae E {q : CoordinatePoint | c<f q} hAbove)⟩

/-- One normalized orientation with the RAW-to-SYMMETRIC correction written in
the final set. No ordinary raw-coordinate affine halfspace is asserted. -/
theorem ae_empty_univ_or_raw_symmetric_halfspace
    (E : Set CoordinatePoint) (hE : MeasurableSet E)
    (hzero : ∀(v : HeisenbergCoordinateMeasure.HorizontalSpace 1)(H : ℕ)(s : ℝ×(ℝ×ℝ)),
      s.1<s.2.1 → s.2.1<s.2.2 →
        HeisenbergDirectionDefectContinuity.horizontalDefectIntegral
          ((H3CoordinateIdentification.coordinateLinearEquiv ⁻¹' E).indicator
            (fun _ : HeisenbergCoordinateMeasure.CoordinateSpace 1 => (1 : ℝ))) H v s=0) :
    E =ᵐ[(volume : Measure CoordinatePoint)] (∅ : Set CoordinatePoint) ∨
      E =ᵐ[(volume : Measure CoordinatePoint)] (univ : Set CoordinatePoint) ∨
        ∃(f : CoordinatePoint→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
          E =ᵐ[(volume : Measure CoordinatePoint)]
            {p : CoordinatePoint | c<f (p.1,p.2-p.1.1*p.1.2/2)} := by
  rcases ae_empty_univ_or_symmetric_strict_halfspace E hE hzero with hEmpty | hFull | hHalf
  · exact Or.inl hEmpty
  · exact Or.inr (Or.inl hFull)
  · rcases hHalf with ⟨f,c,hf,hBelow | hAbove⟩
    · right
      right
      refine ⟨-f,-c,neg_ne_zero.mpr hf,?_⟩
      simpa only [_root_.neg_apply,neg_lt_neg_iff,symmetricHomeomorph_apply] using hBelow
    · right
      right
      refine ⟨f,c,hf,?_⟩
      simpa only [symmetricHomeomorph_apply] using hAbove

end
end RicciVerification.H3ZeroDefectClassification

#print axioms RicciVerification.H3ZeroDefectClassification.symmetricHomeomorph
#print axioms RicciVerification.H3ZeroDefectClassification.symmetricHomeomorph_apply
#print axioms RicciVerification.H3ZeroDefectClassification.symmetricHomeomorph_symm_apply
#print axioms RicciVerification.H3ZeroDefectClassification.symmetricHomeomorph_eq_planeSymmetric
#print axioms RicciVerification.H3ZeroDefectClassification.symmetricHomeomorph_measurePreserving
#print axioms RicciVerification.H3ZeroDefectClassification.symmetricHomeomorph_symm_measurePreserving
#print axioms RicciVerification.H3ZeroDefectClassification.symmetricImage
#print axioms RicciVerification.H3ZeroDefectClassification.symmetricImage_eq_preimage
#print axioms RicciVerification.H3ZeroDefectClassification.symmetricImage_compl
#print axioms RicciVerification.H3ZeroDefectClassification.measurableSet_symmetricImage
#print axioms RicciVerification.H3ZeroDefectClassification.mem_symmetricImage_apply_iff
#print axioms RicciVerification.H3ZeroDefectClassification.phaseInterior_symmetricImage
#print axioms RicciVerification.H3ZeroDefectClassification.mem_phaseInterior_symmetricImage
#print axioms RicciVerification.H3ZeroDefectClassification.mem_phaseSupport_symmetricImage
#print axioms RicciVerification.H3ZeroDefectClassification.mem_phaseBoundary_symmetricImage
#print axioms RicciVerification.H3ZeroDefectClassification.phaseBoundary_symmetricImage
#print axioms RicciVerification.H3ZeroDefectClassification.boundary_saturated_of_pointedGood
#print axioms RicciVerification.H3ZeroDefectClassification.boundary_union_of_pointedGood
#print axioms RicciVerification.H3ZeroDefectClassification.boundary_symmetric_constraint_of_pointedGood
#print axioms RicciVerification.H3ZeroDefectClassification.image_boundary_constraint_of_zero_box_defects
#print axioms RicciVerification.H3ZeroDefectClassification.ae_raw_of_symmetricImage_ae
#print axioms RicciVerification.H3ZeroDefectClassification.ae_empty_univ_or_symmetric_strict_halfspace
#print axioms RicciVerification.H3ZeroDefectClassification.ae_empty_univ_or_raw_symmetric_halfspace
