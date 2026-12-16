module

public import RicciVerification.GrushinRoundEntryProjection

/-! One absolute entry-normal bound for BOTH actual finite I/L maps.
Near the entry face the actual shell exclusion makes the orthogonal
projection an actual marked cap point, so the GENUINE inverse Lipschitz
bound applies. Points of target height at least1/2 use the unit source
height bound. No normal-preservation premise is used. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 theorem roundPrototypeShell_inverse_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q w : roundAnnulusCylinder),
      dist (q : UnitSpace) (w : UnitSpace)≤(C : ℝ)*dist (roundPrototypeShell k q) (roundPrototypeShell k w) := by
  obtain ⟨A,_hA,_hfA,hiA⟩ := iFiniteRoundShellHomeomorph_bilateral_lipschitz
  obtain ⟨B,_hB,_hfB,hiB⟩ := lFiniteRoundShellHomeomorph_bilateral_lipschitz
  let C : NNReal := max 2 (max A B)
  have hAC : A≤C := (le_max_left A B).trans (le_max_right 2 (max A B))
  have hBC : B≤C := (le_max_right A B).trans (le_max_right 2 (max A B))
  refine ⟨C,le_max_left _ _,?_⟩
  intro k q w
  cases k
  · have h := (hiA.weaken hAC).dist_le_mul (iFiniteRoundShellHomeomorph q) (iFiniteRoundShellHomeomorph w)
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at h
    exact h
  · have h := (hiB.weaken hBC).dist_le_mul (lFiniteRoundShellHomeomorph q) (lFiniteRoundShellHomeomorph w)
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at h
    exact h

 theorem roundPrototypeShell_entry_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q : roundAnnulusCylinder),
      (q : UnitSpace) 2≤(C : ℝ)*roundPrototypeShell k q 2 := by
  obtain ⟨C,hC,hi⟩ := roundPrototypeShell_inverse_uniform
  refine ⟨C,hC,?_⟩
  intro k q
  have hpn := roundPrototypeParent_entry_nonneg k _ (roundPrototypeShell_mem k q)
  by_cases hz : roundPrototypeShell k q 2<(1/2 : ℝ)
  · have hg := roundPrototypeShell_low_gauge_annulus k q hz
    let p := roundPrototypeShell k q
    let w := roundEntryCapPreimage p hg
    have hwh : (w : UnitSpace) 2=0 := roundEntryCapPreimage_height p hg
    have hw : roundPrototypeShell k w=roundEntryProjection p := roundEntryCapPreimage_shell k p hg
    have hcoord := coordinate_abs_sub_le_dist (q : UnitSpace) (w : UnitSpace) 2
    rw [hwh,sub_zero,abs_of_nonneg q.property.2.1] at hcoord
    have hb := hi k q w
    rw [hw,roundEntryProjection_distance,abs_of_nonneg hpn] at hb
    exact hcoord.trans hb
  · have hN : (1/2 : ℝ)≤roundPrototypeShell k q 2 := le_of_not_gt hz
    have hCr : (2 : ℝ)≤(C : ℝ) := by exact_mod_cast hC
    have hm := mul_le_mul_of_nonneg_right hCr hpn
    linarith only [hm,hN,q.property.2.2]

 theorem roundSolidLimit_leaf_entry_uniform :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q : roundSolidCylinder)
      (hr : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖),
      (q : UnitSpace) 2≤(C : ℝ)*roundSolidLimit k q 2 := by
  obtain ⟨C,hC,hi⟩ := roundPrototypeShell_entry_uniform
  refine ⟨C,hC,?_⟩
  intro k q hr
  rw [roundSolidLimit_leaf k q hr]
  exact hi k (roundSolidAsAnnulus q hr)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_inverse_uniform
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_entry_uniform
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_leaf_entry_uniform
