module

public import RicciVerification.GrushinSquareDirectionBounds
public import RicciVerification.GrushinTaperedBoundaryPointBounds
public import RicciVerification.GrushinAngularBoundaryMembership
public import RicciVerification.GrushinRadialNormalizationBounds

/-! Actual joint quantitative bounds for the original marked angular maps.
The physical boundary points are on the ENTIRE actual section frontier;
their nonzero norm margin comes from the proved actual common kernel.
Joint estimates pay changes of BOTH label width and physical height.
Only the forward angular family is bounded here; the inverse is separate. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iTaperedBoundaryLabel iTaperedSquareSphereHomeomorph originalHorizontalPoint iOriginalAngularHomeomorph

 theorem iSmallTaperWidth_le_original {η : ℝ} (hη : η≤1/16) : η≤3/7 :=
    hη.trans (by norm_num)

 theorem iTaperedBoundaryPoint_frontier {η : ℝ} (hη0 : 0<η) (hη : η≤3/7)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    iTaperedBoundaryPoint hη0 hη z x∈frontier (iTaperedCenteredSection η z) := by
  exact iTaperedBoundaryPoint_frontier_from_labels hη0 hη z x

 theorem iTaperedBoundaryPoint_norm_lower {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z : HorizontalLevel) (x : sphere (0 : CrossSpace) 1) :
    7*η/9900≤‖iTaperedBoundaryPoint hη0 (iSmallTaperWidth_le_original hη) z x‖ := by
  let ρ : NNReal := ⟨7*η/9900,by positivity⟩
  have hρ : 0<ρ := by change (0 : ℝ)<7*η/9900;positivity
  exact kernelFrontier_norm_lower (E:=CrossSpace) (S:=iTaperedCenteredSection η z)
    (x:=iTaperedBoundaryPoint hη0 (iSmallTaperWidth_le_original hη) z x) (ρ:=ρ) hρ (iTaperedCenteredSection_common_kernel hη0.le hη z).1
    (iTaperedCenteredSection_common_kernel hη0.le hη z).2 (iTaperedCenteredSection_isCompact η z).isClosed
    (iTaperedBoundaryPoint_frontier hη0 (iSmallTaperWidth_le_original hη) z x)


 theorem iOriginalAngularHomeomorph_joint {η : ℝ} (hη0 : 0<η) (hη : η≤1/16)
    (z w : HorizontalLevel) (x y : sphere (0 : CrossSpace) 1) :
    dist (iOriginalAngularHomeomorph hη0 hη z x) (iOriginalAngularHomeomorph hη0 hη w y)≤
      (320000000/(7*η/9900))*dist x y+(1600000000/(7*η/9900))*dist z w := by
  have hρ : 0<7*η/9900 := by positivity
  have h := normalize_dist_bound hρ
    (iTaperedBoundaryPoint hη0 (iSmallTaperWidth_le_original hη) z x)
    (iTaperedBoundaryPoint hη0 (iSmallTaperWidth_le_original hη) w y)
    (iTaperedBoundaryPoint_norm_lower hη0 hη z x) (iTaperedBoundaryPoint_norm_lower hη0 hη w y)
  have hb := mul_le_mul_of_nonneg_left (iTaperedBoundaryPoint_joint hη0 (iSmallTaperWidth_le_original hη) z w x y)
    (by positivity : 0≤2/(7*η/9900))
  change dist (iOriginalAngularHomeomorph hη0 hη z x : CrossSpace)
    (iOriginalAngularHomeomorph hη0 hη w y : CrossSpace)≤_
  rw [iOriginalAngularHomeomorph_apply,iOriginalAngularHomeomorph_apply,
    ←normalize_reciprocal_formula,←normalize_reciprocal_formula]
  exact h.trans (hb.trans_eq (by ring))

 theorem iOriginalAngularHomeomorph_joint_lipschitz {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    ∃C : NNReal,1≤C ∧ LipschitzWith C
      (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iOriginalAngularHomeomorph hη0 hη p.1 p.2) := by
  have hρ : 0<7*η/9900 := by positivity
  let C : NNReal := ⟨1+1920000000/(7*η/9900),by positivity⟩
  refine ⟨C,?_,LipschitzWith.of_dist_le_mul (f:=fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 =>
    iOriginalAngularHomeomorph hη0 hη p.1 p.2) ?_⟩
  · change (1 : ℝ)≤1+1920000000/(7*η/9900)
    have hpos : (0 : ℝ)≤1920000000/(7*η/9900) := by positivity
    linarith only [hpos]
  · intro p q
    have h := iOriginalAngularHomeomorph_joint hη0 hη p.1 q.1 p.2 q.2
    have hz : dist p.1 q.1≤dist p q := by change dist p.1 q.1≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_left _ _
    have hx : dist p.2 q.2≤dist p q := by change dist p.2 q.2≤max (dist p.1 q.1) (dist p.2 q.2);exact le_max_right _ _
    have h0 := mul_le_mul_of_nonneg_left hz (by positivity : 0≤1600000000/(7*η/9900))
    have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0≤320000000/(7*η/9900))
    change dist (iOriginalAngularHomeomorph hη0 hη p.1 p.2)
      (iOriginalAngularHomeomorph hη0 hη q.1 q.2)≤(1+1920000000/(7*η/9900))*dist p q
    calc
      _ ≤ _ := h
      _ ≤ (320000000/(7*η/9900))*dist p q+(1600000000/(7*η/9900))*dist p q := add_le_add h1 h0
      _ = (1920000000/(7*η/9900))*dist p q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

 theorem iOriginalAngularHomeomorph_joint_continuous {η : ℝ} (hη0 : 0<η) (hη : η≤1/16) :
    Continuous (fun p : HorizontalLevel×sphere (0 : CrossSpace) 1 => iOriginalAngularHomeomorph hη0 hη p.1 p.2) := by
  obtain ⟨C,hC,h⟩ := iOriginalAngularHomeomorph_joint_lipschitz hη0 hη
  exact h.continuous

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.iSmallTaperWidth_le_original
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryPoint_frontier
#print axioms RicciVerification.Grushin.Wu.iTaperedBoundaryPoint_norm_lower
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_joint
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_joint_lipschitz
#print axioms RicciVerification.Grushin.Wu.iOriginalAngularHomeomorph_joint_continuous
