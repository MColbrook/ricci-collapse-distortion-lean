module

public import RicciVerification.L1CutTranslation
public import RicciVerification.L1CutRegularScales
public import RicciVerification.L1SourceRunCharges
public import RicciVerification.L1SourceBadTriples
public import RicciVerification.L1MacroscopicChargePacking
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-! Exact LEFT recentering of actual regular cuts and global source-run charges.

Author: source_inventory AI, explicitly authorized to author this new file.
Earlier source/strategy reviews and separate phase/real-line/X/flag authorship
are disclosed. The author is excluded from independent reviews of this body.
No Lean, SSH, native proof checks, native logs or Comparator were run here.

Reuse: L1CutTranslation already proves cutIndicator_left_smul, actual boundary
invariance and leftHorizontalEnergy_eq. Its leftWordBall_eq_smul and canonical
finite-set action/intersection/difference/cardinality APIs give the missing
local-volume and energy covariance below. The original FOUR clauses of
SourceRegularThrough are all preserved, with exactly the same B and horizon.

This is LEFT cut translation, not longitudinal reanchoring of one right orbit.
For every integer exponent n, membership of (t*p)*g^n in t*A is exactly
membership of p*g^n in A. Thus the whole projected integer slice is unchanged.
The original global source tags and sourceRunScale transport exactly, without
eligibility, clipping, a new cut per ball, or any choice of orbit representative.
The same g and the original right-power order are retained throughout.

The actual union of endpoint points over every start and signed integer time
also transports on the LEFT. Recentring by a inverse sends the actual anchored
endpoint region to the literal origin macroscopicEndpointRegion. Consequently
every finite weighted charge sum, in particular macroscopicWeightedCharge,
equals the ORIGINAL untruncated cut's anchored sum. These are identities, not
charge-smallness, convergence, classification, corona or NY conclusions.

The explicit recenteredCut is exactly A.map (Equiv.mulLeft a inverse).toEmbedding,
and is proved equal to the ordinary pointwise left action a inverse * A.
All ranks, signs, empty cuts/windows and zero natural radii are retained where
their definitions permit them. Nonzero projection is required exactly by the
actual projected-orbit/run-charge definitions. No word-cost restriction on the
translation or change of the common regularity coefficient is imposed.

Owned cut/word-ball/orbit/run/charge suppliers retain their original primary
and separately credited mathematical_review draft provenance. Canonical
pointwise finite-set action APIs retain Floris van Doorn's and Yael Dillies'
Apache2 attribution. Canonical finite-set sums, images/maps, group equivalences
and real casts retain their original Lean/Mathlib notices and contributors. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
open scoped Pointwise BigOperators

namespace RicciVerification.L1RegularCutTranslations
noncomputable section
open RicciVerification.Lattice RicciVerification.L1Perimeter
open RicciVerification.L1MacroscopicChargeBands RicciVerification.L1MacroscopicChargePacking

theorem leftWordBall_left_mul {m : ℕ} (t c : Point m) (R : ℕ) :
    leftWordBall (t*c) R=t • leftWordBall c R := by
  simp only [leftWordBall_eq_smul,smul_smul]

theorem localCutVolume_left_smul (A : Finset (Point 2)) (t c : Point 2) (R : ℕ) :
    localCutVolume (t • A) (t*c) R=localCutVolume A c R := by
  unfold localCutVolume
  rw [leftWordBall_left_mul,←Finset.smul_finset_inter]
  exact Finset.card_smul_finset t _

theorem localOutsideVolume_left_smul (A : Finset (Point 2)) (t c : Point 2) (R : ℕ) :
    localOutsideVolume (t • A) (t*c) R=localOutsideVolume A c R := by
  unfold localOutsideVolume
  rw [leftWordBall_left_mul,←Finset.smul_finset_sdiff]
  exact Finset.card_smul_finset t _

/-- Reuse the existing word-energy covariance and binary-cut translation law. -/
theorem leftHorizontalEnergy_cut_left_smul {m : ℕ} (A : Finset (Point m))
    (t c : Point m) (R : ℕ) :
    leftHorizontalEnergy (cutIndicator (t • A)) (t*c) R=
      leftHorizontalEnergy (cutIndicator A) c R := by
  simp only [leftHorizontalEnergy_eq,mul_assoc,cutIndicator_left_smul]

/-- Every original regularity clause, including both density lower bounds
and the boundary energy lower bound, has exactly the same coefficient/horizon. -/
theorem sourceRegularThrough_left_smul (A : Finset (Point 2)) (t : Point 2)
    (B N : ℕ) (hreg : SourceRegularThrough A B N) :
    SourceRegularThrough (t • A) B N := by
  rcases hreg with ⟨hInside,hOutside,hEnergy,hBoundary⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc r hr hrN
    obtain ⟨b,rfl⟩ := (Equiv.mulLeft t).surjective c
    simp only [Equiv.coe_mulLeft] at *
    have hb : b∈A := (Finset.mul_mem_smul_finset_iff t).mp hc
    rw [localCutVolume_left_smul]
    exact hInside b hb r hr hrN
  · intro c hc r hr hrN
    obtain ⟨b,rfl⟩ := (Equiv.mulLeft t).surjective c
    simp only [Equiv.coe_mulLeft] at *
    have hb : b∉A := by
      intro hbA
      exact hc ((Finset.mul_mem_smul_finset_iff t).mpr hbA)
    rw [localOutsideVolume_left_smul]
    exact hOutside b hb r hr hrN
  · intro c r hr hrN
    obtain ⟨b,rfl⟩ := (Equiv.mulLeft t).surjective c
    simp only [Equiv.coe_mulLeft] at *
    rw [leftHorizontalEnergy_cut_left_smul]
    exact hEnergy b r hr hrN
  · intro c s hc hcs r hr hrN
    obtain ⟨b,rfl⟩ := (Equiv.mulLeft t).surjective c
    simp only [Equiv.coe_mulLeft] at *
    have hb : b∈A := (Finset.mul_mem_smul_finset_iff t).mp hc
    have hbs : b*s.value∉A := by
      intro hbsA
      apply hcs
      have hmem : t*(b*s.value)∈t • A :=
        (Finset.mul_mem_smul_finset_iff t).mpr hbsA
      simpa only [mul_assoc] using hmem
    rw [leftHorizontalEnergy_cut_left_smul]
    exact hBoundary b s hb hbs r hr hrN

theorem sourceRegularThrough_left_smul_iff (A : Finset (Point 2)) (t : Point 2)
    (B N : ℕ) :
    SourceRegularThrough (t • A) B N ↔ SourceRegularThrough A B N := by
  constructor
  · intro h
    have hh := sourceRegularThrough_left_smul (t • A) t⁻¹ B N h
    simpa only [smul_smul,inv_mul_cancel,one_smul] using hh
  · exact sourceRegularThrough_left_smul A t B N

/-- The full actual finite cut, moved from anchor a to the origin. -/
def recenteredCut {m : ℕ} (A : Finset (Point m)) (a : Point m) : Finset (Point m) :=
  A.map (Equiv.mulLeft a⁻¹).toEmbedding

theorem recenteredCut_eq_left_smul {m : ℕ} (A : Finset (Point m)) (a : Point m) :
    recenteredCut A a=a⁻¹ • A := by
  ext q
  change (q∈A.map (Equiv.mulLeft a⁻¹).toEmbedding) ↔ q∈a⁻¹ • A
  rw [Finset.mem_map,Finset.mem_smul_finset] <;> rfl

theorem sourceRegularThrough_recenteredCut (A : Finset (Point 2)) (a : Point 2)
    (B N : ℕ) (hreg : SourceRegularThrough A B N) :
    SourceRegularThrough (recenteredCut A a) B N := by
  rw [recenteredCut_eq_left_smul]
  exact sourceRegularThrough_left_smul A a⁻¹ B N hreg

/-- LEFT cut/basepoint translation leaves the ENTIRE integer slice unchanged. -/
theorem projectedOrbitSlice_left_smul {m : ℕ} (A : Finset (Point m))
    (t p g : Point m) (hg : g.x≠0 ∨ g.y≠0) :
    projectedOrbitSlice (t • A) (t*p) g hg=projectedOrbitSlice A p g hg := by
  ext n
  simp only [mem_projectedOrbitSlice,mul_assoc,Finset.mul_mem_smul_finset_iff]

theorem sourceOrbitRunTags_left_smul {m : ℕ} (A : Finset (Point m))
    (t g : Point m) (hg : g.x≠0 ∨ g.y≠0) :
    sourceOrbitRunTags (t • A) g hg=t • sourceOrbitRunTags A g hg := by
  ext q
  obtain ⟨p,rfl⟩ := (Equiv.mulLeft t).surjective q
  simp only [Equiv.coe_mulLeft] at *
  simp only [Finset.mul_mem_smul_finset_iff,mem_sourceOrbitRunTags,
    projectedOrbitSlice_left_smul]

/-- No tag-eligibility hypothesis is needed: these global slices are equal. -/
theorem sourceRunScale_left_smul {m : ℕ} (A : Finset (Point m))
    (t g : Point m) (hg : g.x≠0 ∨ g.y≠0) (p : Point m) :
    sourceRunScale (t • A) g hg (t*p)=sourceRunScale A g hg p := by
  simp only [sourceRunScale,projectedOrbitSlice_left_smul]

theorem localSourceRunTags_left_smul {m : ℕ} (A : Finset (Point m))
    (t g : Point m) (hg : g.x≠0 ∨ g.y≠0) (T : Finset (Point m)) (j : ℕ) :
    localSourceRunTags (t • A) g hg (t • T) j=t • localSourceRunTags A g hg T j := by
  ext q
  obtain ⟨p,rfl⟩ := (Equiv.mulLeft t).surjective q
  simp only [Equiv.coe_mulLeft] at *
  simp only [localSourceRunTags,Finset.mem_filter,sourceOrbitRunTags_left_smul,
    Finset.mul_mem_smul_finset_iff,sourceRunScale_left_smul]

theorem localSourceRunCharge_left_smul {m : ℕ} (A : Finset (Point m))
    (t g : Point m) (hg : g.x≠0 ∨ g.y≠0) (T : Finset (Point m)) (j : ℕ) :
    localSourceRunCharge (t • A) g hg (t • T) j=localSourceRunCharge A g hg T j := by
  simp only [localSourceRunCharge,localSourceRunTags_left_smul,Finset.card_smul_finset]

/-- Every start and signed right-power endpoint is transported, with the same g. -/
theorem orbitEndpointRegion_left_smul {m : ℕ} (P : Finset (Point m))
    (t g : Point m) (I : Finset ℤ) :
    orbitEndpointRegion (t • P) g I=t • orbitEndpointRegion P g I := by
  ext q
  obtain ⟨x,rfl⟩ := (Equiv.mulLeft t).surjective q
  simp only [Equiv.coe_mulLeft] at *
  rw [mem_orbitEndpointRegion,Finset.mul_mem_smul_finset_iff,mem_orbitEndpointRegion]
  constructor
  · rintro ⟨p,hp,n,hn,hpx⟩
    rcases Finset.mem_smul_finset.mp hp with ⟨b,hb,hbp⟩
    change t*b=p at hbp
    subst p
    have he : b*g^n=x := mul_left_cancel (by simpa only [mul_assoc] using hpx)
    exact ⟨b,hb,n,hn,he⟩
  · rintro ⟨p,hp,n,hn,hpx⟩
    refine ⟨t*p,(Finset.mul_mem_smul_finset_iff t).mpr hp,n,hn,?_⟩
    simp only [mul_assoc,hpx]

theorem anchoredEndpointRegion_left_smul (t a : Point 2) (H M r : ℕ) (g : Point 2) :
    anchoredEndpointRegion (t*a) H M r g=t • anchoredEndpointRegion a H M r g := by
  simp only [anchoredEndpointRegion,leftWordBall_left_mul,orbitEndpointRegion_left_smul]

theorem anchoredEndpointRegion_left_recenter (a : Point 2) (H M r : ℕ) (g : Point 2) :
    a⁻¹ • anchoredEndpointRegion a H M r g=macroscopicEndpointRegion H M r g := by
  have h := anchoredEndpointRegion_left_smul a⁻¹ a H M r g
  simpa only [inv_mul_cancel,anchoredEndpointRegion,macroscopicEndpointRegion] using h.symm

theorem localSourceRunCharge_left_recenter (A : Finset (Point 2)) (a g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r j : ℕ) :
    localSourceRunCharge (a⁻¹ • A) g hg (macroscopicEndpointRegion H M r g) j=
      localSourceRunCharge A g hg (anchoredEndpointRegion a H M r g) j := by
  rw [←anchoredEndpointRegion_left_recenter a H M r g]
  exact localSourceRunCharge_left_smul A a⁻¹ g hg (anchoredEndpointRegion a H M r g) j

/-- Exact coefficient-one equality for EVERY finite scale set, including empty. -/
theorem finite_weightedCharge_left_recenter (A : Finset (Point 2)) (a g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) (J : Finset ℕ) :
    (∑j∈J,(2 : ℝ)^j*
      (localSourceRunCharge (a⁻¹ • A) g hg (macroscopicEndpointRegion H M r g) j : ℝ))=
      ∑j∈J,(2 : ℝ)^j*
        (localSourceRunCharge A g hg (anchoredEndpointRegion a H M r g) j : ℝ) := by
  apply Finset.sum_congr rfl
  intro j _hj
  rw [localSourceRunCharge_left_recenter A a g hg H M r j]

/-- Stable consumer interface: actual origin charge is the original anchored sum. -/
theorem macroscopicWeightedCharge_left_recenter (A : Finset (Point 2)) (a g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) :
    macroscopicWeightedCharge (a⁻¹ • A) g hg H M r=
      ∑j∈macroscopicScaleSet M r,(2 : ℝ)^j*
        (localSourceRunCharge A g hg (anchoredEndpointRegion a H M r g) j : ℝ) := by
  simpa only [macroscopicWeightedCharge,macroscopicCharge] using
    finite_weightedCharge_left_recenter A a g hg H M r (macroscopicScaleSet M r)

theorem macroscopicWeightedCharge_recenteredCut (A : Finset (Point 2)) (a g : Point 2)
    (hg : g.x≠0 ∨ g.y≠0) (H M r : ℕ) :
    macroscopicWeightedCharge (recenteredCut A a) g hg H M r=
      ∑j∈macroscopicScaleSet M r,(2 : ℝ)^j*
        (localSourceRunCharge A g hg (anchoredEndpointRegion a H M r g) j : ℝ) := by
  rw [recenteredCut_eq_left_smul]
  exact macroscopicWeightedCharge_left_recenter A a g hg H M r

/-- The chosen actual cut preserves the common B/N and all genuine weighted
charges simultaneously. No charge-smallness or subsequence premise is assumed. -/
theorem recenteredCut_regular_and_weightedCharge (A : Finset (Point 2)) (a : Point 2)
    (B N : ℕ) (hreg : SourceRegularThrough A B N) :
    SourceRegularThrough (recenteredCut A a) B N ∧
      ∀(g : Point 2)(hg : g.x≠0 ∨ g.y≠0)(H M r : ℕ),
        macroscopicWeightedCharge (recenteredCut A a) g hg H M r=
          ∑j∈macroscopicScaleSet M r,(2 : ℝ)^j*
            (localSourceRunCharge A g hg (anchoredEndpointRegion a H M r g) j : ℝ) := by
  refine ⟨sourceRegularThrough_recenteredCut A a B N hreg,?_⟩
  intro g hg H M r
  exact macroscopicWeightedCharge_recenteredCut A a g hg H M r

end
end RicciVerification.L1RegularCutTranslations

#print axioms RicciVerification.L1RegularCutTranslations.leftWordBall_left_mul
#print axioms RicciVerification.L1RegularCutTranslations.localCutVolume_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.localOutsideVolume_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.leftHorizontalEnergy_cut_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.sourceRegularThrough_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.sourceRegularThrough_left_smul_iff
#print axioms RicciVerification.L1RegularCutTranslations.recenteredCut
#print axioms RicciVerification.L1RegularCutTranslations.recenteredCut_eq_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.sourceRegularThrough_recenteredCut
#print axioms RicciVerification.L1RegularCutTranslations.projectedOrbitSlice_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.sourceOrbitRunTags_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.sourceRunScale_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.localSourceRunTags_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.localSourceRunCharge_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.orbitEndpointRegion_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.anchoredEndpointRegion_left_smul
#print axioms RicciVerification.L1RegularCutTranslations.anchoredEndpointRegion_left_recenter
#print axioms RicciVerification.L1RegularCutTranslations.localSourceRunCharge_left_recenter
#print axioms RicciVerification.L1RegularCutTranslations.finite_weightedCharge_left_recenter
#print axioms RicciVerification.L1RegularCutTranslations.macroscopicWeightedCharge_left_recenter
#print axioms RicciVerification.L1RegularCutTranslations.macroscopicWeightedCharge_recenteredCut
#print axioms RicciVerification.L1RegularCutTranslations.recenteredCut_regular_and_weightedCharge