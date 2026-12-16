module

public import RicciVerification.GrushinTaperedHorizontalFamily
public import RicciVerification.GrushinKernelRadialFrontier

/-! The ACTUAL parent square centered about the ACTUAL original tube axis.
All heights have an explicit kernel ball; cap heights have the larger ball3.
A fixed exact rational taper is chosen only after proving its numeric
bounds. Its actual inner body occupies at most one half of every parent
boundary ray. This gap statement does not itself construct a shell. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 def iCenteredParentSection (z : HorizontalLevel) : Set CrossSpace :=
    {u | u+originalHorizontalPoint zeroLabelParameter z∈referenceSectionRectangle 3 3 0}

 theorem originalHorizontalAxis_lateral (z : HorizontalLevel) :
    |originalHorizontalPoint zeroLabelParameter z 0|≤5/2 ∧
      |originalHorizontalPoint zeroLabelParameter z 1|≤5/2 := by
  have h := iThickCore_lateral_le_five_halves
    (iClosedStripSystem.gluedHomeomorph (horizontalAxisParameter z)).property
  have hc := congrArg crossCoordinates (horizontalAxisParameter_lift z)
  rw [iOriginalHeightHomeomorph_cross,crossCoordinates_joinCrossHeight] at hc
  have h0 := congrArg (fun x : CrossSpace => x 0) hc
  have h1 := congrArg (fun x : CrossSpace => x 1) hc
  change (iClosedStripSystem.gluedHomeomorph (horizontalAxisParameter z) : UnitSpace) 0=
    originalHorizontalPoint zeroLabelParameter z 0 at h0
  change (iClosedStripSystem.gluedHomeomorph (horizontalAxisParameter z) : UnitSpace) 1=
    originalHorizontalPoint zeroLabelParameter z 1 at h1
  simpa only [h0,h1] using h

 theorem iCenteredParentSection_convex (z : HorizontalLevel) : Convex ℝ (iCenteredParentSection z) := by
  intro x hx y hy a b ha hb hab
  change a • x+b • y+originalHorizontalPoint zeroLabelParameter z∈referenceSectionRectangle 3 3 0
  have he : a • (x+originalHorizontalPoint zeroLabelParameter z)+
      b • (y+originalHorizontalPoint zeroLabelParameter z)=
      a • x+b • y+originalHorizontalPoint zeroLabelParameter z := by
    rw [smul_add,smul_add]
    calc
      _ = a • x+b • y+(a+b) • originalHorizontalPoint zeroLabelParameter z := by rw [add_smul];abel
      _ = _ := by rw [hab,one_smul]
  rw [←he]
  exact referenceSectionRectangle_convex 3 3 0 hx hy ha hb hab

 theorem iCenteredParentSection_isClosed (z : HorizontalLevel) : IsClosed (iCenteredParentSection z) := by
  change IsClosed ((fun u : CrossSpace => u+originalHorizontalPoint zeroLabelParameter z) ⁻¹'
    referenceSectionRectangle 3 3 0)
  have hc : IsClosed (referenceSectionRectangle (3 : ℝ) 3 0) := by
    exact (isClosed_le (by fun_prop : Continuous (fun p : CrossSpace => |p 0|)) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous (fun p : CrossSpace => |p 1-0|)) continuous_const)
  exact hc.preimage (by fun_prop)

 theorem iCenteredParentSection_common_kernel (z : HorizontalLevel) :
    closedBall (0 : CrossSpace) (1/2)⊆iCenteredParentSection z ∧
      ∀p∈closedBall (0 : CrossSpace) (1/2),StarConvex ℝ p (iCenteredParentSection z) := by
  have hmem (p : CrossSpace) (hp : p∈closedBall (0 : CrossSpace) (1/2)) : p∈iCenteredParentSection z := by
    have hnorm : ‖p‖≤1/2 := by simpa only [mem_closedBall,dist_zero_right] using hp
    have h0 := PiLp.norm_apply_le p (0 : Fin 2)
    have h1 := PiLp.norm_apply_le p (1 : Fin 2)
    change |p 0|≤‖p‖ at h0
    change |p 1|≤‖p‖ at h1
    have ha := originalHorizontalAxis_lateral z
    change |p 0+originalHorizontalPoint zeroLabelParameter z 0|≤3 ∧
      |p 1+originalHorizontalPoint zeroLabelParameter z 1-0|≤3
    constructor
    · exact (abs_add_le _ _).trans (by linarith only [h0,hnorm,ha.1])
    · simpa only [sub_zero] using (abs_add_le (p 1) (originalHorizontalPoint zeroLabelParameter z 1)).trans
        (by linarith only [h1,hnorm,ha.2])
  exact ⟨hmem,fun p hp => (iCenteredParentSection_convex z).starConvex (hmem p hp)⟩

 theorem iCenteredParentSection_cap_kernel (z : HorizontalLevel)
    (hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)) :
    closedBall (0 : CrossSpace) 3⊆iCenteredParentSection z ∧
      ∀p∈closedBall (0 : CrossSpace) 3,StarConvex ℝ p (iCenteredParentSection z) := by
  have ha : originalHorizontalPoint zeroLabelParameter z=0 := by
    rcases hz with h | h
    · rw [originalHorizontalPoint_first_stub zeroLabelParameter z h]
      ext d;fin_cases d <;> rfl
    · rw [originalHorizontalPoint_last_stub zeroLabelParameter z h]
      ext d;fin_cases d <;> rfl
  have he : iCenteredParentSection z=referenceSectionRectangle 3 3 0 := by
    ext p
    simp only [iCenteredParentSection,mem_ofPred_eq,ha,add_zero]
  rw [he]
  have hzero : referenceBendPlane (0,0)=(0 : CrossSpace) := by ext d;fin_cases d <;> rfl
  have h (p : CrossSpace) (hp : p∈closedBall (0 : CrossSpace) 3) :=
    referenceSectionRectangle_kernel (r:=3) (s:=3) (level:=0) (ρ:=3) (le_refl _) (le_refl _)
      (c:=p) (by rw [hzero];exact mem_closedBall.mp hp)
  exact ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩

 theorem iCenteredParentSection_outer (z : HorizontalLevel) {p : CrossSpace}
    (hp : p∈iCenteredParentSection z) : ‖p‖≤11 := by
  have haxis := originalHorizontalAxis_lateral z
  have haxisMem : originalHorizontalPoint zeroLabelParameter z∈referenceSectionRectangle (5/2) (5/2) 0 := by
    exact ⟨haxis.1,by simpa only [sub_zero] using haxis.2⟩
  have h0 : referenceBendPlane (0,0)=(0 : CrossSpace) := by ext d;fin_cases d <;> rfl
  have ha := referenceSectionRectangle_outer (r:=5/2) (by norm_num) (le_refl _) haxisMem
  rw [h0,dist_zero_right] at ha
  have hb := referenceSectionRectangle_outer (r:=3) (by norm_num) (le_refl _) hp
  rw [h0,dist_zero_right] at hb
  have hh : ‖p‖≤‖p+originalHorizontalPoint zeroLabelParameter z‖+‖originalHorizontalPoint zeroLabelParameter z‖ := by
    calc
      _ = ‖(p+originalHorizontalPoint zeroLabelParameter z)-originalHorizontalPoint zeroLabelParameter z‖ := by congr 1;abel
      _ ≤ _ := norm_sub_le _ _
  linarith only [ha,hb,hh]

 theorem iCenteredParentSection_isCompact (z : HorizontalLevel) : IsCompact (iCenteredParentSection z) := by
  apply (isCompact_closedBall (0 : CrossSpace) 11).of_isClosed_subset (iCenteredParentSection_isClosed z)
  intro p hp
  simpa only [mem_closedBall,dist_zero_right] using iCenteredParentSection_outer z hp

 def iShellTaperWidth : ℝ := 1/1000000000000
 def iShellTaperEpsilon : ℝ := (24/25)*iShellTaperWidth

 theorem iShellTaperChoice : 0< iShellTaperWidth ∧ iShellTaperWidth≤1/16 ∧
    80000000*iShellTaperWidth≤1/4 ∧ 0< iShellTaperEpsilon ∧ iShellTaperEpsilon≤72/175 := by
  norm_num [iShellTaperWidth,iShellTaperEpsilon]

 theorem iShellTaper_parent_ray_gap (z : HorizontalLevel) {v : CrossSpace}
    (hv : v∈frontier (iCenteredParentSection z)) :
    0<gauge (iTaperedCenteredSection iShellTaperWidth z) v ∧
      1/gauge (iTaperedCenteredSection iShellTaperWidth z) v≤1/2 := by
  have hη0 := iShellTaperChoice.1
  have hη := iShellTaperChoice.2.1
  have hsmall := iShellTaperChoice.2.2.1
  have hρ : 0<7*iShellTaperWidth/9900 := by positivity
  have hk := iTaperedCenteredSection_common_kernel hη0.le hη z
  have htwo : 2≤gauge (iTaperedCenteredSection iShellTaperWidth z) v := by
    by_cases hz : (z : ℝ)≤ iOriginalStubPhysicalHeight ∨ 7-iOriginalStubPhysicalHeight≤(z : ℝ)
    · have hp := iCenteredParentSection_cap_kernel z hz
      have hn := kernelFrontier_norm_lower (ρ:=(3 : NNReal)) (by norm_num) hp.1 hp.2
        (iCenteredParentSection_isClosed z) hv
      have ho : iTaperedCenteredSection iShellTaperWidth z⊆closedBall (0 : CrossSpace) (6/7) := by
        intro p hp
        have h := iTaperedCenteredSection_outer hη0.le (by linarith only [hη]) z hp
        have hb : max (80000000*iShellTaperWidth) (6/7 : ℝ)≤6/7 := max_le (by linarith only [hsmall]) (le_refl _)
        simpa only [mem_closedBall,dist_zero_right] using h.trans hb
      have hg := kernelGauge_norm_lower hρ hk.1 (by norm_num : (0 : ℝ)≤6/7) ho v
      norm_num only [NNReal.coe_ofNat] at hn
      norm_num at hg
      linarith only [hn,hg]
    · have hp := iCenteredParentSection_common_kernel z
      have hn := kernelFrontier_norm_lower (ρ:=(1/2 : NNReal)) (by norm_num) hp.1 hp.2
        (iCenteredParentSection_isClosed z) hv
      have hl : iOriginalStubPhysicalHeight≤(z : ℝ) := (lt_of_not_ge (not_or.mp hz).1).le
      have hu : (z : ℝ)≤7-iOriginalStubPhysicalHeight := (lt_of_not_ge (not_or.mp hz).2).le
      have ho : iTaperedCenteredSection iShellTaperWidth z⊆closedBall (0 : CrossSpace) (1/4) := by
        intro p hp
        change p∈centeredOriginalHorizontalSection (iTaperedPhysicalWidth iShellTaperWidth z) z at hp
        rw [iTaperedPhysicalWidth_middle hl hu] at hp
        have h := (centeredOriginalHorizontalSection_outer_radius hη0.le z hp).trans hsmall
        simpa only [mem_closedBall,dist_zero_right] using h
      have hg := kernelGauge_norm_lower hρ hk.1 (by norm_num : (0 : ℝ)≤1/4) ho v
      norm_num at hn hg
      linarith only [hn,hg]
  have hg : 0<gauge (iTaperedCenteredSection iShellTaperWidth z) v := by linarith only [htwo]
  exact ⟨hg,(div_le_iff₀ hg).mpr (by linarith only [htwo])⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.originalHorizontalAxis_lateral
#print axioms RicciVerification.Grushin.Wu.iCenteredParentSection_convex
#print axioms RicciVerification.Grushin.Wu.iCenteredParentSection_isClosed
#print axioms RicciVerification.Grushin.Wu.iCenteredParentSection_common_kernel
#print axioms RicciVerification.Grushin.Wu.iCenteredParentSection_cap_kernel
#print axioms RicciVerification.Grushin.Wu.iCenteredParentSection_outer
#print axioms RicciVerification.Grushin.Wu.iCenteredParentSection_isCompact
#print axioms RicciVerification.Grushin.Wu.iShellTaperChoice
#print axioms RicciVerification.Grushin.Wu.iShellTaper_parent_ray_gap
