module

public import RicciVerification.GrushinFiniteRoundShellHomeomorph
public import RicciVerification.GrushinParentFaces

/-! The ORIGINAL marked straight chart sends every full outer lateral
point and both full cap annuli to the literal I parent frontier. No
identity on filled inner cap disks or on whole end stubs is asserted. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] markedStraightAnnulusHomeomorph

 theorem iBlock_frontier_of_crossGauge_three {q : UnitSpace} (hq : q∈iBlock)
    (hg : crossGauge (crossCoordinates q)=3) : q∈frontier iBlock := by
  change max |q 0| |q 1|=3 at hg
  rcases le_total |q 0| |q 1| with h | h
  · rw [max_eq_right h] at hg
    by_cases hn : q 1≤0
    · have he : q 1=(-3 : ℝ) := by rw [abs_of_nonpos hn] at hg;linarith only [hg]
      exact mem_frontier_of_coordinate_lower 1 (fun _ hx => hx.2.1.1) hq he
    · have he : q 1=(3 : ℝ) := by rwa [abs_of_nonneg (le_of_not_ge hn)] at hg
      exact mem_frontier_of_coordinate_upper 1 (fun _ hx => hx.2.1.2) hq he
  · rw [max_eq_left h] at hg
    by_cases hn : q 0≤0
    · have he : q 0=(-3 : ℝ) := by rw [abs_of_nonpos hn] at hg;linarith only [hg]
      exact mem_frontier_of_coordinate_lower 0 (fun _ hx => hx.1.1) hq he
    · have he : q 0=(3 : ℝ) := by rwa [abs_of_nonneg (le_of_not_ge hn)] at hg
      exact mem_frontier_of_coordinate_upper 0 (fun _ hx => hx.1.2) hq he

 theorem markedStraightAnnulusMap_mem_parent (q : roundAnnulusCylinder) :
    markedStraightAnnulusMap (q : UnitSpace)∈iBlock := by
  have hs : squareAnnulusCylinder⊆iBlock := by
    rw [squareAnnulusCylinder_eq_source]
    exact Set.diff_subset
  simpa only [markedStraightAnnulusHomeomorph_apply] using
    hs (markedStraightAnnulusHomeomorph q).property

 theorem markedStraightAnnulusMap_outer_frontier (q : roundAnnulusCylinder)
    (hq : ‖crossCoordinates (q : UnitSpace)‖=1) :
    markedStraightAnnulusMap (q : UnitSpace)∈frontier iBlock := by
  apply iBlock_frontier_of_crossGauge_three (markedStraightAnnulusMap_mem_parent q)
  have hp : 0<‖cornerRotation (crossCoordinates (q : UnitSpace))‖ := by rw [cornerRotation_norm,hq];norm_num
  change crossGauge (roundToSquare (cornerRotation (crossCoordinates (q : UnitSpace))))=3
  rw [roundToSquare_gauge hp,cornerRotation_norm,hq]
  norm_num [squareRadius]

 theorem markedStraightAnnulusMap_cap_frontier (q : roundAnnulusCylinder)
    (hq : (q : UnitSpace) 2=0 ∨ (q : UnitSpace) 2=1) :
    markedStraightAnnulusMap (q : UnitSpace)∈frontier iBlock := by
  rcases hq with h | h
  · apply mem_frontier_of_coordinate_lower (S:=iBlock) 2 (fun _ hx => hx.2.2.1) (markedStraightAnnulusMap_mem_parent q)
    change 7*(q : UnitSpace) 2=0
    rw [h,mul_zero]
  · apply mem_frontier_of_coordinate_upper (S:=iBlock) 2 (fun _ hx => hx.2.2.2) (markedStraightAnnulusMap_mem_parent q)
    change 7*(q : UnitSpace) 2=7
    rw [h,mul_one]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iBlock_frontier_of_crossGauge_three
#print axioms RicciVerification.Grushin.Wu.markedStraightAnnulusMap_mem_parent
#print axioms RicciVerification.Grushin.Wu.markedStraightAnnulusMap_outer_frontier
#print axioms RicciVerification.Grushin.Wu.markedStraightAnnulusMap_cap_frontier
