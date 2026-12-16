module

public import RicciVerification.GrushinLabelRadiusMatching

/-! True Euclidean outer radii of actual centered horizontal sections.
The zero-label-width section is exactly the singleton zero at every height.
Actual constructed point matching to that section pays the radius bound.
No sharp local model, tapered-image identity or shell is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem centeredOriginalHorizontalSection_zero_radius (z : HorizontalLevel) :
    centeredOriginalHorizontalSection 0 z={0} := by
  ext v
  constructor
  · rintro ⟨q,hq,he⟩
    have h0 : (q : UnitSpace) 0=0 := abs_eq_zero.mp (le_antisymm hq.1 (abs_nonneg _))
    have h1 : (q : UnitSpace) 1=0 := abs_eq_zero.mp (le_antisymm hq.2 (abs_nonneg _))
    have hs : horizontalSourceAt q z=horizontalSourceAt zeroLabelParameter z := by
      apply Subtype.ext
      ext d
      fin_cases d
      · exact h0
      · exact h1
      · rfl
    have hp : originalHorizontalPoint q z=originalHorizontalPoint zeroLabelParameter z := by
      unfold originalHorizontalPoint
      rw [hs]
    change originalHorizontalPoint q z-originalHorizontalPoint zeroLabelParameter z=v at he
    rw [hp,sub_self] at he
    exact mem_singleton_iff.mpr he.symm
  · intro hv
    have he : v=0 := mem_singleton_iff.mp hv
    rw [he]
    exact centeredOriginalHorizontalSection_zero (by norm_num) z

 theorem centeredOriginalHorizontalSection_outer_radius {r : ℝ} (hr : 0≤r) (z : HorizontalLevel)
    {u : CrossSpace} (hu : u∈centeredOriginalHorizontalSection r z) : ‖u‖≤80000000*r := by
  by_cases hr0 : r=0
  · subst r
    rw [centeredOriginalHorizontalSection_zero_radius] at hu
    have hu0 : u=0 := mem_singleton_iff.mp hu
    rw [hu0]
    norm_num
  · have hrp : 0<r := lt_of_le_of_ne hr (Ne.symm hr0)
    obtain ⟨v,hv,hd⟩ := centeredOriginalHorizontalSection_width_height_matching (s:=0) hrp (by norm_num) (by norm_num) z z hu
    rw [centeredOriginalHorizontalSection_zero_radius] at hv
    have hv0 : v=0 := mem_singleton_iff.mp hv
    rw [hv0] at hd
    simpa only [sub_zero,dist_self,mul_zero,add_zero,abs_of_pos hrp] using hd

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_zero_radius
#print axioms RicciVerification.Grushin.Wu.centeredOriginalHorizontalSection_outer_radius
