module

public import RicciVerification.L1ProjectedOrbitSlices
public import RicciVerification.IntegerRunTranslation
public import RicciVerification.L1LatticeBoundary

/-! Actual finite source-group crossings and constant-phase runs.
Translation covariance connects orbit anchors; every occupied point is
covered. Central drift is allowed with nonzero projection. Canonical
finite-image and pointwise-action proofs retain pinned Mathlib/TauCeti
Apache2 attribution. No continuum or corona theorem is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped Pointwise symmDiff
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice IntegerRuns

 theorem projectedOrbitSlice_translate {m : ℕ} (A : Finset (Point m))
    (a g : Point m) (hg : g.x≠0 ∨ g.y≠0) (k : ℤ) :
    projectedOrbitSlice A (a*g^k) g hg=translateCut (projectedOrbitSlice A a g hg) k := by
  ext n
  rw [mem_projectedOrbitSlice,mem_translateCut,mem_projectedOrbitSlice]
  rw [mul_assoc,←zpow_add]
  have he : k+n=n+k := by omega
  rw [he]

 def orbitCrossings {m : ℕ} (A : Finset (Point m)) (g : Point m) : Finset (Point m) :=
    ((MulOpposite.op g⁻¹) • A)∆A

 theorem mem_orbitCrossings {m : ℕ} (A : Finset (Point m)) (g x : Point m) :
    x∈orbitCrossings A g ↔ ¬(x∈A ↔ x*g∈A) := by
  have hmem : x∈MulOpposite.op g⁻¹ • A ↔ x*g∈A := by
    simp only [Finset.mem_smul_finset,smul_eq_iff_eq_inv_smul,exists_eq_right]
    simp
  simp only [orbitCrossings,Finset.mem_symmDiff,hmem]
  tauto

 theorem card_orbitCrossings {m : ℕ} (A : Finset (Point m)) (g : Point m) :
    (orbitCrossings A g).card=rightBoundaryCard A g := by
  change rightBoundaryCard A g⁻¹=rightBoundaryCard A g
  exact rightBoundaryCard_inv A g

 theorem orbitCrossing_iff_slice {m : ℕ} (A : Finset (Point m))
    (g p : Point m) (hg : g.x≠0 ∨ g.y≠0) :
    p∈orbitCrossings A g ↔ 0∈crossingStarts (projectedOrbitSlice A p g hg) := by
  rw [mem_orbitCrossings,mem_crossingStarts]
  simp only [mem_projectedOrbitSlice,zpow_zero,mul_one,zero_add,zpow_one]

 def sourceOrbitRunTags {m : ℕ} (A : Finset (Point m)) (g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) : Finset (Point m) :=
    (orbitCrossings A g).filter (fun p => 0∈runTags (projectedOrbitSlice A p g hg))

 theorem mem_sourceOrbitRunTags {m : ℕ} (A : Finset (Point m))
    (g p : Point m) (hg : g.x≠0 ∨ g.y≠0) :
    p∈sourceOrbitRunTags A g hg ↔ 0∈runTags (projectedOrbitSlice A p g hg) := by
  constructor
  · intro hp;exact (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr
      ⟨(orbitCrossing_iff_slice A g p hg).mpr (Finset.mem_filter.mp hp).1,hp⟩

 def sourceOrbitRunPoints {m : ℕ} (A : Finset (Point m)) (p g : Point m)
    (hg : g.x≠0 ∨ g.y≠0) : Finset (Point m) :=
    (run (projectedOrbitSlice A p g hg) 0).image (fun n : ℤ => p*g^n)

 theorem card_sourceOrbitRunPoints {m : ℕ} (A : Finset (Point m))
    (p g : Point m) (hg : g.x≠0 ∨ g.y≠0) :
    (sourceOrbitRunPoints A p g hg).card=runLength (projectedOrbitSlice A p g hg) 0 := by
  rw [sourceOrbitRunPoints,Finset.card_image_of_injective _ (projected_orbit_injective p g hg),card_run]

 theorem sourceOrbitRun_phase {m : ℕ} (A : Finset (Point m))
    (g p : Point m) (hg : g.x≠0 ∨ g.y≠0)
    (hp : p∈sourceOrbitRunTags A g hg) {x : Point m}
    (hx : x∈sourceOrbitRunPoints A p g hg) : x∈A ↔ p*g∈A := by
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
  have ht := (mem_sourceOrbitRunTags A g p hg).mp hp
  have h := run_phase ht hn
  simpa only [mem_projectedOrbitSlice,zero_add,zpow_one] using h

 theorem sourceOrbitRuns_cover_cut {m : ℕ} (A : Finset (Point m))
    (g : Point m) (hg : g.x≠0 ∨ g.y≠0) (x : Point m) (hx : x∈A) :
    ∃p∈sourceOrbitRunTags A g hg,x∈sourceOrbitRunPoints A p g hg ∧ p*g∈A := by
  let S := projectedOrbitSlice A x g hg
  have hxS : (0 : ℤ)∈S := by
    apply (mem_projectedOrbitSlice A x g hg 0).mpr
    simpa using hx
  obtain ⟨k,hk,hzero,hphase⟩ := exists_run_cover_cut S 0 hxS
  let p := x*g^k
  have hshift : projectedOrbitSlice A p g hg=translateCut S k :=
    projectedOrbitSlice_translate A x g hg k
  have htag : 0∈runTags (projectedOrbitSlice A p g hg) := by
    rw [hshift,mem_runTags_translate]
    simpa using hk
  have hp : p∈sourceOrbitRunTags A g hg := (mem_sourceOrbitRunTags A g p hg).mpr htag
  have hrun : -k∈run (projectedOrbitSlice A p g hg) 0 := by
    rw [hshift]
    apply (mem_run_translate (show 0+k∈runTags S by simpa using hk) (-k)).mpr
    simpa using hzero
  have hxrun : x∈sourceOrbitRunPoints A p g hg := by
    apply Finset.mem_image.mpr
    refine ⟨-k,hrun,?_⟩
    simp [p,mul_assoc]
  exact ⟨p,hp,hxrun,(sourceOrbitRun_phase A g p hg hp hxrun).mp hx⟩

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.projectedOrbitSlice_translate
#print axioms RicciVerification.L1Perimeter.orbitCrossings
#print axioms RicciVerification.L1Perimeter.mem_orbitCrossings
#print axioms RicciVerification.L1Perimeter.card_orbitCrossings
#print axioms RicciVerification.L1Perimeter.orbitCrossing_iff_slice
#print axioms RicciVerification.L1Perimeter.sourceOrbitRunTags
#print axioms RicciVerification.L1Perimeter.mem_sourceOrbitRunTags
#print axioms RicciVerification.L1Perimeter.sourceOrbitRunPoints
#print axioms RicciVerification.L1Perimeter.card_sourceOrbitRunPoints
#print axioms RicciVerification.L1Perimeter.sourceOrbitRun_phase
#print axioms RicciVerification.L1Perimeter.sourceOrbitRuns_cover_cut
