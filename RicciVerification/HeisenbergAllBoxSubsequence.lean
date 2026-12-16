module

public import RicciVerification.HeisenbergRegularCutCompactness
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sequences

/-! One constructed subsequence for every natural coordinate-box radius.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream fixed-box compactness, local L1 representation,
binary limits and countable-product planning and is excluded from
independent complete-body reviews of this implementation. The author ran
no Lean, SSH, native checks, logs or Comparator.

The actual sequence is j |-> (H |-> localCutSequence H A r hr j).
Its ambient type is the dependent TOPOLOGICAL product of the actual
LocalL1 2 H spaces. Each coordinate range closure is compact by the owned
actual regular-cut application. The product of these compact sets is
compact by canonical Tychonoff, and the actual sequence lies in it.
The canonical countable-Pi FirstCountableTopology instance then allows
IsCompact.tendsto_subseq to construct ONE strictly increasing extraction.
Projection convergence is obtained from tendsto_pi_nhds.

This construction does not assume a diagonal or common-subsequence
hypothesis. No normed-space structure is asserted on the infinite product.
Every source-radius, common regularity and eventual scale-coverage
hypothesis is retained. Every natural H, including zero, is included.
Each coordinate limit is binary almost everywhere for its own exact
boxMeasure 2 H and has a measurable indicator representative. The sets
are an H-indexed family only: no restriction compatibility, single
global cut, global gluing, halfspace or phase classification, or
Naor--Young endpoint is assumed or concluded.

Canonical Tychonoff and countable-product first-countability retain
Johannes Holzl's, Mario Carneiro's and Yury Kudryashov's original pinned
Mathlib attribution and Apache2 notices. Compact sequential extraction
retains Jan-David Salchow's, Patrick Massot's, Yury Kudryashov's and the
original Mathlib contributors' attribution. The local L1, finite
approximation, actual regular-cut compactness and binary-limit inputs
retain their separately recorded owned-source provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace RicciVerification.HeisenbergAllBoxSubsequence
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCutL1Representation
open HeisenbergFinitePrototypeApproximation HeisenbergRegularCutCompactness
open HeisenbergCutIndicatorLimits L1Perimeter

/-- A dependent topological product; no infinite-product norm is introduced. -/
abbrev AllBoxLocalL1 :=
  ∀H : ℕ,LocalL1 2 H

def allBoxCutSequence (A : ℕ→Finset (Lattice.Point 2))
    (r : ℕ→ℕ) (hr : ∀j,1≤r j) : ℕ→AllBoxLocalL1 :=
  fun j H => localCutSequence H A r hr j

def allBoxEnvelope (A : ℕ→Finset (Lattice.Point 2))
    (r : ℕ→ℕ) (hr : ∀j,1≤r j) : Set AllBoxLocalL1 :=
  Set.pi Set.univ (fun H : ℕ => closure (Set.range (localCutSequence H A r hr)))

theorem allBoxCutSequence_mem_envelope (A : ℕ→Finset (Lattice.Point 2))
    (r : ℕ→ℕ) (hr : ∀j,1≤r j) (j : ℕ) :
    allBoxCutSequence A r hr j∈allBoxEnvelope A r hr := by
  change ∀H : ℕ,H∈(Set.univ : Set ℕ)→
    allBoxCutSequence A r hr j H∈closure (Set.range (localCutSequence H A r hr))
  intro H _
  exact subset_closure ⟨j,rfl⟩

theorem isCompact_allBoxEnvelope
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) :
    IsCompact (allBoxEnvelope A r hr) :=
  isCompact_univ_pi (fun H : ℕ =>
    localCutSequence_isCompact_closure_range A r N hr hrtop B hreg hcapacity H)

/-- The common subsequence is constructed by compactness of the actual product set. -/
theorem exists_allBox_product_subsequence
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) :
    ∃u∈allBoxEnvelope A r hr,∃φ : ℕ→ℕ,StrictMono φ ∧
      Tendsto ((allBoxCutSequence A r hr)∘φ) atTop (𝓝 u) := by
  letI : FirstCountableTopology AllBoxLocalL1 := by infer_instance
  exact (isCompact_allBoxEnvelope A r N hr hrtop B hreg hcapacity).tendsto_subseq
    (fun j => allBoxCutSequence_mem_envelope A r hr j)

theorem exists_allBox_coordinate_subsequence
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) :
    ∃(u : AllBoxLocalL1) (φ : ℕ→ℕ),StrictMono φ ∧
      ∀H : ℕ,u H∈closure (Set.range (localCutSequence H A r hr)) ∧
        Tendsto ((localCutSequence H A r hr)∘φ) atTop (𝓝 (u H)) := by
  obtain ⟨u,hu,φ,hφ,hlim⟩ :=
    exists_allBox_product_subsequence A r N hr hrtop B hreg hcapacity
  refine ⟨u,φ,hφ,?_⟩
  intro H
  refine ⟨hu H (Set.mem_univ H),?_⟩
  exact (tendsto_pi_nhds.mp hlim) H

/-- The indicator sets are local representatives, without an asserted global gluing. -/
theorem exists_allBox_indicator_subsequence
    (A : ℕ→Finset (Lattice.Point 2)) (r N : ℕ→ℕ)
    (hr : ∀j,1≤r j) (hrtop : Tendsto r atTop atTop)
    (B : ℕ) (hreg : ∀j,SourceRegularThrough (A j) B (N j))
    (hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j) :
    ∃(u : AllBoxLocalL1) (φ : ℕ→ℕ),StrictMono φ ∧
      (∀H : ℕ,Tendsto ((localCutSequence H A r hr)∘φ) atTop (𝓝 (u H))) ∧
      (∀H : ℕ,∀ᵐ x ∂boxMeasure 2 H,
        (u H : CoordinateSpace 2→ℝ) x=0 ∨ (u H : CoordinateSpace 2→ℝ) x=1) ∧
      ∃E : ℕ→Set (CoordinateSpace 2),
        (∀H : ℕ,MeasurableSet (E H)) ∧
          ∀H : ℕ,(u H : CoordinateSpace 2→ℝ)=ᵐ[boxMeasure 2 H]
            (E H).indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) := by
  obtain ⟨u,φ,hφ,hcoords⟩ :=
    exists_allBox_coordinate_subsequence A r N hr hrtop B hreg hcapacity
  have hconv (H : ℕ) :
      Tendsto ((localCutSequence H A r hr)∘φ) atTop (𝓝 (u H)) :=
    (hcoords H).2
  have hbinary (H : ℕ) :
      ∀ᵐ x ∂boxMeasure 2 H,
        (u H : CoordinateSpace 2→ℝ) x=0 ∨ (u H : CoordinateSpace 2→ℝ) x=1 := by
    have hcut :
        Tendsto
          (fun j : ℕ => localCut H (r (φ j) : ℝ) (natRadius_pos (hr (φ j))) (A (φ j)))
          atTop (𝓝 (u H)) := hconv H
    exact localCut_limit_ae_binary H
      (fun j : ℕ => (r (φ j) : ℝ))
      (fun j : ℕ => natRadius_pos (hr (φ j)))
      (fun j : ℕ => A (φ j)) (u H) hcut
  refine ⟨u,φ,hφ,hconv,hbinary,(fun H => oneSet (u H)),?_,?_⟩
  · intro H
    exact measurableSet_oneSet (u H)
  · intro H
    exact ae_eq_indicator_oneSet_of_ae_binary (u H) (hbinary H)

end
end RicciVerification.HeisenbergAllBoxSubsequence

#print axioms RicciVerification.HeisenbergAllBoxSubsequence.AllBoxLocalL1
#print axioms RicciVerification.HeisenbergAllBoxSubsequence.allBoxCutSequence
#print axioms RicciVerification.HeisenbergAllBoxSubsequence.allBoxEnvelope
#print axioms RicciVerification.HeisenbergAllBoxSubsequence.allBoxCutSequence_mem_envelope
#print axioms RicciVerification.HeisenbergAllBoxSubsequence.isCompact_allBoxEnvelope
#print axioms RicciVerification.HeisenbergAllBoxSubsequence.exists_allBox_product_subsequence
#print axioms RicciVerification.HeisenbergAllBoxSubsequence.exists_allBox_coordinate_subsequence
#print axioms RicciVerification.HeisenbergAllBoxSubsequence.exists_allBox_indicator_subsequence