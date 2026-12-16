module

public import RicciVerification.GrushinLocalDirectedHeight
public import RicciVerification.GrushinOrderedTubeBoxes

/-! Actual cap compatibility margins and nonadjacent directed data for the
original I tube. Exact endpoint frame data and box cap gaps are kernel
reduced. All bounds hold throughout the original closed physical children,
not only the axis. Adjacent-child and exterior gluing remain separate. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 theorem source_i_endpoint_parameter_data :
    UnitStraight iCoreVertices 0 ∧ UnitStraight iCoreVertices 48 ∧
      iUnitPermutation 0 2=2 ∧ unitNeg iCoreVertices 0 2=false ∧
      gridCoord (unitPoint iCoreVertices 0 0) 2=0 ∧
      iUnitPermutation 48 2=2 ∧ unitNeg iCoreVertices 48 2=false ∧
      gridCoord (unitPoint iCoreVertices 48 0) 2=12 := by decide

 theorem iLocalParameter_zero (q : UnitSpace) : iLocalParameter 0 q=q 2 := by
  obtain ⟨hs0,hs48,hp0,hn0,hz0,hp48,hn48,hz48⟩ := source_i_endpoint_parameter_data
  have hbase : corePoint (unitPoint iCoreVertices 0 0) 2=0 := by
    rw [corePoint_apply,hz0]
    norm_num
  simp only [iLocalParameter,if_pos hs0,iSimilarity_inverse_coordinate,hn0,
    Bool.false_eq_true,ite_false,hp0,Fin.val_zero,Nat.cast_zero,zero_add,hbase]
  ring

 theorem iLocalParameter_last (q : UnitSpace) : iLocalParameter 48 q=q 2+42 := by
  obtain ⟨hs0,hs48,hp0,hn0,hz0,hp48,hn48,hz48⟩ := source_i_endpoint_parameter_data
  have hbase : corePoint (unitPoint iCoreVertices 48 0) 2=6 := by
    rw [corePoint_apply,hz48]
    norm_num
  simp only [iLocalParameter,if_pos hs48,iSimilarity_inverse_coordinate,hn48,
    Bool.false_eq_true,ite_false,hp48,hbase]
  change (48 : ℝ)+7*(q 2-6)/7=q 2+42
  ring

 theorem iChildBlock_nonfirst_height (j : Fin 49) (hj : j≠0)
    {q : UnitSpace} (hq : q∈iChildBlock j) : (1/14 : ℝ)≤q 2 := by
  rw [iChildBlock_eq_boxes] at hq
  obtain ⟨a,ha⟩ : ∃a : Fin 2,q∈scaledIntegerBox 14 (iChildBox j a) := by
    rcases hq with hq | hq
    · exact ⟨0,hq⟩
    · exact ⟨1,hq⟩
  obtain ⟨hx0,hx1,hy0,hy1,hz0,hz1⟩ := source_i_tube_box_margins j a
  have hZ : (1 : ℝ)≤((iChildBox j a).lower 2 : ℝ) := by exact_mod_cast hz0 hj
  have hqZ := (ha 2).1
  linarith

 theorem iChildBlock_nonlast_height (j : Fin 49) (hj : j≠48)
    {q : UnitSpace} (hq : q∈iChildBlock j) : q 2≤(97/14 : ℝ) := by
  rw [iChildBlock_eq_boxes] at hq
  obtain ⟨a,ha⟩ : ∃a : Fin 2,q∈scaledIntegerBox 14 (iChildBox j a) := by
    rcases hq with hq | hq
    · exact ⟨0,hq⟩
    · exact ⟨1,hq⟩
  obtain ⟨hx0,hx1,hy0,hy1,hz0,hz1⟩ := source_i_tube_box_margins j a
  have hZ : ((iChildBox j a).upper 2 : ℝ)≤97 := by exact_mod_cast hz1 hj
  have hqZ := (ha 2).2
  linarith

/-- The entire original tube's longitudinal data vanish at each physical cap
at the rate required for compatibility with the prescribed exterior height. -/
theorem iOriginalTubeParameter_cap_margins (q : iThickCore) :
    iOriginalTubeParameter q≤686*(q : UnitSpace) 2 ∧
      49-iOriginalTubeParameter q≤686*(7-(q : UnitSpace) 2) := by
  obtain ⟨j,hq⟩ := Set.mem_iUnion.1 q.property
  have ht := iOriginalTubeParameter_mem q
  have hp := iThickCore_subset_parent q.property
  constructor
  · by_cases hj : j=0
    · subst j
      have he : iOriginalTubeParameter q=(q : UnitSpace) 2 := by
        rw [iOriginalTubeParameter_eq_local 0 q hq,iLocalParameter_zero]
      rw [he]
      linarith [hp.2.2.1]
    · have hZ := iChildBlock_nonfirst_height j hj hq
      linarith [ht.2]
  · by_cases hj : j=48
    · subst j
      have he : iOriginalTubeParameter q=(q : UnitSpace) 2+42 := by
        rw [iOriginalTubeParameter_eq_local 48 q hq,iLocalParameter_last]
      rw [he]
      linarith [hp.2.2.2]
    · have hZ := iChildBlock_nonlast_height j hj hq
      linarith [ht.1]

 theorem iOriginalHeight_cap_margins (q : iThickCore) :
    iOriginalHeight q≤98*(q : UnitSpace) 2 ∧
      7-iOriginalHeight q≤98*(7-(q : UnitSpace) 2) := by
  have h := iOriginalTubeParameter_cap_margins q
  unfold iOriginalHeight
  constructor <;> linarith [h.1,h.2]

/-- A directed data bound for every nonadjacent later-minus-earlier pair. -/
theorem iOriginalHeight_directed_nonadjacent (i j : Fin 49) (hij : i.val+1<j.val)
    (p q : iThickCore) (hp : (p : UnitSpace)∈iChildBlock i) (hq : (q : UnitSpace)∈iChildBlock j) :
    iOriginalHeight q-iOriginalHeight p≤98*directedHeightCost q p := by
  have hg := iChildBlock_ordered_directed_gap i j hij hp hq
  have hpR := iOriginalHeight_mem p
  have hqR := iOriginalHeight_mem q
  linarith [hpR.1,hqR.2]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_endpoint_parameter_data
#print axioms RicciVerification.Grushin.Wu.iLocalParameter_zero
#print axioms RicciVerification.Grushin.Wu.iLocalParameter_last
#print axioms RicciVerification.Grushin.Wu.iChildBlock_nonfirst_height
#print axioms RicciVerification.Grushin.Wu.iChildBlock_nonlast_height
#print axioms RicciVerification.Grushin.Wu.iOriginalTubeParameter_cap_margins
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_cap_margins
#print axioms RicciVerification.Grushin.Wu.iOriginalHeight_directed_nonadjacent
