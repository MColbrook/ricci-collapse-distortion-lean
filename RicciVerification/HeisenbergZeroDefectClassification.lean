module

public import RicciVerification.HeisenbergEuclideanLineDefects
public import RicciVerification.EuclideanAELineClassification
public import RicciVerification.L1FiniteTestPacking

/-! Actual H5 zero horizontal defects give an AE symmetric halfspace.

Primary Codex AI assembly; excluded from independent review of these bodies.
The source_inventory H3 classifier/coset-to-ordinary-line proof, lean_reuse_review
actual symplectic frames/lifts, ordinary-line Euclidean classifier, and the
mathematical_review compactness/finite-test proofs retain their separately
recorded authorship. Canonical Haar/Fubini/essential-convexity and separation
proofs retain their pinned original Mathlib/Tau Ceti licenses and credits.

Only measurability of the actual raw H5 set and EVERY horizontal direction,
finite coordinate box and ordered real triple having zero defect are inputs.
The actual symplectic-coset argument derives ordinary-line AE no alternation
AFTER the symmetric chart. The separately checked Euclidean classifier then
derives both convex representatives and the affine-halfspace alternative.
Pullback uses the actual measure-preserving symmetric chart; its full central
correction and arbitrary nonzero functional are retained. Empty/full cases
remain valid. No ordinary raw-coordinate convexity, phase coverage, boundary
nullity, fixed coset classification or classifier premise remains.

The finite halfspace tests and failed-region packing below instantiate the
actual proved classifier. Their exact horizon guards and minimum radii remain.
All supplied cuts stay global for run scales. This is supporting classification
and approximation, not a corona decomposition or the full NY endpoint. No
new public Comparator target or hosted submission is asserted by this file.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option Elab.async false
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace RicciVerification.HeisenbergZeroDefectClassification
noncomputable section
open Lattice L1Perimeter HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates
open HeisenbergSymmetricMeasure HeisenbergEuclideanLineDefects
open HeisenbergFiniteChargeApproximation L1FiniteTestPacking
open L1CountableGoodScale L1MacroscopicChargePacking L1BoundaryNetMass

theorem raw_ae_eq_of_symCut_ae_eq (E F : Set (CoordinateSpace 2))
    (h : symCut E =ᵐ[(volume : Measure (CoordinateSpace 2))] F) :
    E =ᵐ[(volume : Measure (CoordinateSpace 2))] toSymmetric ⁻¹' F := by
  have hp := (toSymmetric_measurePreserving 2).quasiMeasurePreserving.ae h
  filter_upwards [hp] with q hq
  have hm : toSymmetric q∈symCut E ↔ q∈E := by
    rw [symCut_eq_preimage]
    change fromSymmetric (toSymmetric q)∈E ↔ q∈E
    rw [fromSymmetric_toSymmetric]
  exact hm.symm.trans hq

/-- Full AE classification from actual universal zero box defects, retaining
central coefficients and both trivial alternatives. -/
theorem ae_empty_univ_or_symmetric_halfspace
    (E : Set (CoordinateSpace 2)) (hE : MeasurableSet E) (hzero : ZeroBoxDefects E) :
    E =ᵐ[(volume : Measure (CoordinateSpace 2))] (∅ : Set (CoordinateSpace 2)) ∨
      E =ᵐ[(volume : Measure (CoordinateSpace 2))] (univ : Set (CoordinateSpace 2)) ∨
      ∃(f : CoordinateSpace 2→L[ℝ]ℝ)(c : ℝ),f≠0 ∧
        E =ᵐ[(volume : Measure (CoordinateSpace 2))]
          {q : CoordinateSpace 2 | c<f (toSymmetric q)} := by
  have hlines := all_euclidean_line_sections_noAlternation E hE
    (fun v H t h01 h12 => hzero H v t h01 h12)
  have hclass := EuclideanAELineClassification.coordinate_ae_empty_univ_or_halfspace
    (symCut E) (measurableSet_symCut E hE) hlines
  rcases hclass with hEmpty | hFull | ⟨f,c,hf,hHalf⟩
  · exact Or.inl (by simpa only [Set.preimage_empty] using raw_ae_eq_of_symCut_ae_eq E ∅ hEmpty)
  · exact Or.inr (Or.inl (by
      simpa only [Set.preimage_univ] using raw_ae_eq_of_symCut_ae_eq E univ hFull))
  · exact Or.inr (Or.inr ⟨f,c,hf,
      raw_ae_eq_of_symCut_ae_eq E {q : CoordinateSpace 2 | c<f q} hHalf⟩)

/-- The auxiliary classifier required by finite testing is now PROVED. -/
theorem classifies_symmetricHalfspaceModels :
    ClassifiesZeroBoxDefects symmetricHalfspaceModels := by
  intro E hE hzero
  rcases ae_empty_univ_or_symmetric_halfspace E hE hzero with hEmpty | hFull | ⟨f,c,hf,hHalf⟩
  · exact ⟨∅,Or.inl rfl,hEmpty⟩
  · exact ⟨univ,Or.inr (Or.inl rfl),hFull⟩
  · exact ⟨{q : CoordinateSpace 2 | c<f (toSymmetric q)},
      Or.inr (Or.inr ⟨f,c,hf,rfl⟩),hHalf⟩

theorem exists_uniform_finite_halfspace_test
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),
      n+1≤r → SourceRegularThrough A B ((n+1)*r) → AnchoredPrefixChargeTests n A a r →
        ∃S : Set (CoordinateSpace 2),S∈symmetricHalfspaceModels ∧
          localCutError H (r : ℝ) (a⁻¹ • A) S<epsilon :=
  HeisenbergFiniteChargeApproximation.exists_uniform_finite_halfspace_test
    classifies_symmetricHalfspaceModels B H epsilon hepsilon

theorem exists_fourteenR_local_halfspace_test
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(R rho : ℕ),
      n+1≤rho → (n+1)*rho≤14*R → SourceRegularThrough A B (14*R) →
      AnchoredPrefixChargeTests n A a rho →
        ∃S : Set (CoordinateSpace 2),S∈symmetricHalfspaceModels ∧
          localCutError H (rho : ℝ) (a⁻¹ • A) S<epsilon :=
  HeisenbergFiniteChargeApproximation.exists_fourteenR_local_halfspace_test
    classifies_symmetricHalfspaceModels B H epsilon hepsilon

/-- Every failed continuum halfspace approximation at eligible boundary-net
centers/levels is counted, with the original explicit horizon obligations. -/
theorem exists_uniform_failed_halfspace_packing
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n L : ℕ,∀(A : Finset (Point 2))(N : ℕ)(parent : Point 2)(R rho : ℕ)
      (K : Finset ℕ),SourceRegularThrough A B N → 1≤R →
      (∀k∈K,n+1≤2^k) → (∀k∈K,2^k≤rho) →
      prefixChargeHorizon n*rho≤N →
      R+(14*(n+5)+(n+1)*(n+1))*rho+(n+1)≤N →
      prefixTopThreshold n*(∑k∈K,
        ((failedModelCenters symmetricHalfspaceModels H epsilon A k
          (boundaryNet A parent R k)).card : ℝ)*(((2^k : ℕ) : ℝ)^5))≤
        ((prefixDirections n).card : ℝ)*
          regularBadMassBudget B (n+1) (n+1) (n+1) L R rho :=
  exists_uniform_failed_model_packing symmetricHalfspaceModels
    classifies_symmetricHalfspaceModels B H epsilon hepsilon

end
end RicciVerification.HeisenbergZeroDefectClassification
end

#print axioms RicciVerification.HeisenbergZeroDefectClassification.raw_ae_eq_of_symCut_ae_eq
#print axioms RicciVerification.HeisenbergZeroDefectClassification.ae_empty_univ_or_symmetric_halfspace
#print axioms RicciVerification.HeisenbergZeroDefectClassification.classifies_symmetricHalfspaceModels
#print axioms RicciVerification.HeisenbergZeroDefectClassification.exists_uniform_finite_halfspace_test
#print axioms RicciVerification.HeisenbergZeroDefectClassification.exists_fourteenR_local_halfspace_test
#print axioms RicciVerification.HeisenbergZeroDefectClassification.exists_uniform_failed_halfspace_packing
