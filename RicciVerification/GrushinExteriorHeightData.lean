module

public import RicciVerification.GrushinOriginalTubeDirected

/-! Unconditional compatibility of the original complete thick-core height
with the identity height on the entire exterior of the parent interior.
Both ordered mixed pairs are proved. The actual cap margins pay the cap
cases; the actual lateral margin pays all remaining exterior points.
No shell, radial transversality or framing conclusion is asserted. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

 theorem cross_coordinate_abs_sub_le (q r : UnitSpace) (k : Fin 2) :
    |q k.castSucc-r k.castSucc|≤dist (crossCoordinates q) (crossCoordinates r) := by
  have h := PiLp.norm_apply_le (crossCoordinates q-crossCoordinates r) k
  rw [PiLp.sub_apply,Real.norm_eq_abs] at h
  have hq : crossCoordinates q k=q k.castSucc := by fin_cases k <;> rfl
  have hr : crossCoordinates r k=r k.castSucc := by fin_cases k <;> rfl
  rw [hq,hr] at h
  exact h

/-- At intermediate physical heights, any exterior point has a lateral gap
of at least one half from the whole original closed thick core. -/
theorem iThickCore_exterior_cross_gap (q : iThickCore) {y : UnitSpace}
    (hy : y∉interior iBlock) (hy0 : 0<y 2) (hy7 : y 2<7) :
    (1/2 : ℝ)≤dist (crossCoordinates q) (crossCoordinates y) := by
  by_contra hn
  have hd : dist (crossCoordinates q) (crossCoordinates y)<(1/2 : ℝ) := lt_of_not_ge hn
  have hp := iThickCore_lateral_le_five_halves q.property
  have hxB : |(q : UnitSpace) 0-y 0|≤dist (crossCoordinates q) (crossCoordinates y) :=
    cross_coordinate_abs_sub_le q y 0
  have hyB : |(q : UnitSpace) 1-y 1|≤dist (crossCoordinates q) (crossCoordinates y) :=
    cross_coordinate_abs_sub_le q y 1
  have hx := abs_le.mp hxB
  have hY := abs_le.mp hyB
  have hpx := abs_le.mp hp.1
  have hpy := abs_le.mp hp.2
  have hx0 : (-3 : ℝ)<y 0 := by linarith [hx.2,hpx.1]
  have hx1 : y 0<(3 : ℝ) := by linarith [hx.1,hpx.2]
  have hy1 : (-3 : ℝ)<y 1 := by linarith [hY.2,hpy.1]
  have hy2 : y 1<(3 : ℝ) := by linarith [hY.1,hpy.2]
  apply hy
  rw [iBlock_eq_parentBox]
  apply mem_interior_actual_box
  intro k
  fin_cases k <;> norm_num [openScaledIntegerBox,iParentBox]
  · exact ⟨hx0,hx1⟩
  · exact ⟨hy1,hy2⟩
  · exact ⟨hy0,hy7⟩

/-- Both directions are required by the directed infimum extension. This
covers the WHOLE exterior, including every parent face and both caps. -/
theorem iOriginalHeight_exterior_directed (q : iThickCore) {y : UnitSpace}
    (hy : y∉interior iBlock) :
    iOriginalHeight q-y 2≤128*directedHeightCost q y ∧
      y 2-iOriginalHeight q≤128*directedHeightCost y q := by
  have hR := iOriginalHeight_mem q
  have hcap := iOriginalHeight_cap_margins q
  have hp := iThickCore_subset_parent q.property
  have hc0 := directedHeightCost_nonneg (q : UnitSpace) y
  have hc1 := directedHeightCost_nonneg y (q : UnitSpace)
  by_cases hy0 : y 2≤0
  · constructor
    · unfold directedHeightCost
      linarith [le_max_left ((q : UnitSpace) 2-y 2) 0,
        dist_nonneg (x:=crossCoordinates q) (y:=crossCoordinates y),hcap.1,hp.2.2.1]
    · linarith [hR.1]
  · by_cases hy7 : 7≤y 2
    · constructor
      · linarith [hR.2]
      · unfold directedHeightCost
        linarith [le_max_left (y 2-(q : UnitSpace) 2) 0,
          dist_nonneg (x:=crossCoordinates y) (y:=crossCoordinates q),hcap.2,hp.2.2.2]
    · have hgap := iThickCore_exterior_cross_gap q hy (lt_of_not_ge hy0) (lt_of_not_ge hy7)
      constructor
      · unfold directedHeightCost
        linarith [hR.2,le_max_right ((q : UnitSpace) 2-y 2) 0]
      · unfold directedHeightCost
        rw [dist_comm (crossCoordinates y) (crossCoordinates q)]
        linarith [hR.1,le_max_right (y 2-(q : UnitSpace) 2) 0]

 theorem iOriginalHeight_exterior_agreement (q : iThickCore)
    (hq : (q : UnitSpace)∉interior iBlock) : iOriginalHeight q=(q : UnitSpace) 2 := by
  have h := iOriginalHeight_exterior_directed q hq
  rw [directedHeightCost_self,mul_zero] at h
  linarith [h.1,h.2]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.cross_coordinate_abs_sub_le
#print axioms RicciVerification.Grushin.Wu.iThickCore_exterior_cross_gap
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_exterior_directed
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_exterior_agreement
