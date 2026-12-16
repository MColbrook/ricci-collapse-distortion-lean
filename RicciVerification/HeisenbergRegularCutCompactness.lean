module

public import RicciVerification.HeisenbergFinitePrototypeApproximation
public import RicciVerification.FinitePrototypeCompactness
public import RicciVerification.HeisenbergCutIndicatorLimits
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Actual fixed-box compactness for regular H5 cut sequences.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream actual finite approximations, local L1
representation and binary-limit planning and is excluded from independent
complete-body reviews of this implementation. The author ran no Lean,
SSH, native checks, logs or Comparator.

The finite-approximation predicate is constructed here from the ACTUAL
eventually_finite_localCut_approximation supplier. It is not an application
hypothesis. The generic compactness supplier then adds a finite early
prefix, proves total boundedness, and uses canonical completeness of Lp
over the complete target real line to obtain a compact range closure and
a strictly increasing convergent subsequence. Every positive natural
radius, divergence, common source-regularity coefficient and eventual
scale-coverage hypothesis is explicit.

The limit is represented almost everywhere by a measurable indicator
for the EXACT restricted boxMeasure 2 H, via the owned canonical
convergence-in-measure/AE-subsequence binary-limit proof. H=0 is included.
H is fixed before extraction: both the subsequence and its limit may
depend on H. There is no one common subsequence for all boxes, no
compatible global cut or gluing assertion, no halfspace or phase
classification, and no Naor--Young endpoint.

The actual finite approximation, generic finite-net compactness and
binary-limit suppliers retain their separately recorded owned-source
provenance. Canonical complete Lp spaces, total boundedness, closed-set
compactness and sequential extraction retain the original pinned
Mathlib/Lean attribution and Apache2 notices, including Zhouhang Zhou,
Jeremy Avigad, Robert Y. Lewis, Johannes Holzl, Mario Carneiro,
Sebastien Gouezel, Patrick Massot and Yury Kudryashov through those imports. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciVerification.HeisenbergRegularCutCompactness
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCutL1Representation
open HeisenbergFinitePrototypeApproximation HeisenbergCutIndicatorLimits
open FinitePrototypeCompactness L1Perimeter

/-- Actual local cut objects at every positive natural source radius. -/
def localCutSequence (H : ℕ) (A : ℕ→Finset (Lattice.Point 2))
    (r : ℕ→ℕ) (hr : ∀j,1≤r j) : ℕ→LocalL1 2 H :=
  fun j => localCut H (r j : ℝ) (natRadius_pos (hr j)) (A j)

/-- Finite approximation is proved from the actual regular-cut supplier. -/
theorem localCutSequence_eventuallyFiniteApproximation
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) (H : ℕ) :
    EventuallyFiniteApproximation (localCutSequence H A r hr) := by
  intro ε hε
  exact eventually_finite_localCut_approximation A r N hr hrtop B hreg hcapacity H hε

theorem localCutSequence_totallyBounded_range
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) (H : ℕ) :
    TotallyBounded (Set.range (localCutSequence H A r hr)) :=
  totallyBounded_range_of_eventual_approximation (localCutSequence H A r hr)
    (localCutSequence_eventuallyFiniteApproximation A r N hr hrtop B hreg hcapacity H)

theorem localCutSequence_isCompact_closure_range
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) (H : ℕ) :
    IsCompact (closure (Set.range (localCutSequence H A r hr))) := by
  letI : Fact ((1 : ℝ≥0∞)≤1) := ⟨le_rfl⟩
  exact isCompact_closure_range_of_eventual_approximation (localCutSequence H A r hr)
    (localCutSequence_eventuallyFiniteApproximation A r N hr hrtop B hreg hcapacity H)

theorem localCutSequence_exists_convergent_subsequence
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) (H : ℕ) :
    ∃u∈closure (Set.range (localCutSequence H A r hr)),
      ∃φ : ℕ→ℕ,StrictMono φ ∧
        Tendsto ((localCutSequence H A r hr)∘φ) atTop (𝓝 u) := by
  letI : Fact ((1 : ℝ≥0∞)≤1) := ⟨le_rfl⟩
  exact exists_convergent_subsequence_of_eventual_approximation
    (localCutSequence H A r hr)
    (localCutSequence_eventuallyFiniteApproximation A r N hr hrtop B hreg hcapacity H)

/-- Extraction is for this fixed H; no simultaneous all-box subsequence is asserted. -/
theorem localCutSequence_exists_indicator_limit
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) (H : ℕ) :
    ∃u∈closure (Set.range (localCutSequence H A r hr)),
      ∃φ : ℕ→ℕ,StrictMono φ ∧
        Tendsto ((localCutSequence H A r hr)∘φ) atTop (𝓝 u) ∧
          ∃E : Set (CoordinateSpace 2),MeasurableSet E ∧
            (u : CoordinateSpace 2→ℝ)=ᵐ[boxMeasure 2 H]
              E.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) := by
  obtain ⟨u,hu,φ,hφ,hlim⟩ :=
    localCutSequence_exists_convergent_subsequence A r N hr hrtop B hreg hcapacity H
  have hcut :
      Tendsto
        (fun j : ℕ => localCut H (r (φ j) : ℝ) (natRadius_pos (hr (φ j))) (A (φ j)))
        atTop (𝓝 u) := hlim
  obtain ⟨E,hEmeas,hEeq⟩ :=
    localCut_limit_exists_measurable_indicator H
      (fun j : ℕ => (r (φ j) : ℝ))
      (fun j : ℕ => natRadius_pos (hr (φ j)))
      (fun j : ℕ => A (φ j)) u hcut
  exact ⟨u,hu,φ,hφ,hlim,E,hEmeas,hEeq⟩

end
end RicciVerification.HeisenbergRegularCutCompactness

#print axioms RicciVerification.HeisenbergRegularCutCompactness.localCutSequence
#print axioms RicciVerification.HeisenbergRegularCutCompactness.localCutSequence_eventuallyFiniteApproximation
#print axioms RicciVerification.HeisenbergRegularCutCompactness.localCutSequence_totallyBounded_range
#print axioms RicciVerification.HeisenbergRegularCutCompactness.localCutSequence_isCompact_closure_range
#print axioms RicciVerification.HeisenbergRegularCutCompactness.localCutSequence_exists_convergent_subsequence
#print axioms RicciVerification.HeisenbergRegularCutCompactness.localCutSequence_exists_indicator_limit