module

public import RicciVerification.L1SourceOrbitRuns

/-! Actual source-run endpoint charges, with coefficient one before every
finite cut, projected direction, finite window and finite scale set.
This adapts the proved integer endpoint-counting pattern. Canonical
finite disjoint unions retain pinned Mathlib Apache2 attribution.
The charges count endpoints, not weighted run lengths or NY profiles. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice IntegerRuns

 def sourceRunScale {m : ℕ} (A : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (p : Point m) : ℕ := runScale (projectedOrbitSlice A p g hg) 0

 def localSourceRunTags {m : ℕ} (A : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (T : Finset (Point m)) (j : ℕ) : Finset (Point m) :=
    (sourceOrbitRunTags A g hg).filter (fun p => sourceRunScale A g hg p=j ∧ p∈T)

 def localSourceRunCharge {m : ℕ} (A : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (T : Finset (Point m)) (j : ℕ) : ℕ :=
    (localSourceRunTags A g hg T j).card

 theorem localSourceRunTags_disjoint {m : ℕ} (A : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (T : Finset (Point m)) {i j : ℕ} (hij : i≠j) :
    Disjoint (localSourceRunTags A g hg T i) (localSourceRunTags A g hg T j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  exact hij ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)

 theorem local_source_run_endpoint_budget {m : ℕ} (A : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (T : Finset (Point m)) (J : Finset ℕ) :
    (∑j∈J,localSourceRunCharge A g hg T j)≤((orbitCrossings A g)∩T).card := by
  have hd : (J : Set ℕ).PairwiseDisjoint (localSourceRunTags A g hg T) := by
    intro i _ j _ hij
    exact localSourceRunTags_disjoint A g hg T hij
  have hs : J.biUnion (localSourceRunTags A g hg T)⊆(orbitCrossings A g)∩T := by
    intro p hp
    obtain ⟨j,_,hpj⟩ := Finset.mem_biUnion.mp hp
    have ht := (Finset.mem_filter.mp hpj).1
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp hpj).2.2⟩
  calc
    _ = (J.biUnion (localSourceRunTags A g hg T)).card := (Finset.card_biUnion hd).symm
    _ ≤ _ := Finset.card_le_card hs

 theorem source_run_endpoint_boundary_budget {m : ℕ} (A : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) (T : Finset (Point m)) (J : Finset ℕ) :
    (∑j∈J,localSourceRunCharge A g hg T j)≤rightBoundaryCard A g := by
  exact (local_source_run_endpoint_budget A g hg T J).trans
    ((Finset.card_le_card Finset.inter_subset_left).trans (card_orbitCrossings A g).le)

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.sourceRunScale
#print axioms RicciVerification.L1Perimeter.localSourceRunTags
#print axioms RicciVerification.L1Perimeter.localSourceRunCharge
#print axioms RicciVerification.L1Perimeter.localSourceRunTags_disjoint
#print axioms RicciVerification.L1Perimeter.local_source_run_endpoint_budget
#print axioms RicciVerification.L1Perimeter.source_run_endpoint_boundary_budget
