module

public import RicciVerification.GrushinCollarAxis

/-! Exact two-segment parametrizations of the actual source I/L axes.
The physical collar axis is associated with its genuine source unit arcs;
no geometric tube equivalence is inferred from this finite association. -/
@[expose] public section
noncomputable section
open Set AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

abbrev UnitArcTime := Icc (0 : ℝ) 1

def referenceArcParameter (straight : Prop) [Decidable straight] (u : UnitArcTime) : UnitSpace :=
  if (u : ℝ) ≤ 1/2 then
    lineMap (corePoint (0,0,0)) (corePoint (0,0,7)) (2*(u : ℝ))
  else lineMap (corePoint (0,0,7))
    (if straight then corePoint (0,0,14) else corePoint (0,7,7)) (2*(u : ℝ)-1)

theorem referenceArcParameter_mem (straight : Prop) [Decidable straight] (u : UnitArcTime) :
    referenceArcParameter straight u∈unitReferenceArc straight := by
  by_cases hu : (u : ℝ) ≤ 1/2
  · exact Or.inl (by
      rw [referenceArcParameter,if_pos hu]
      apply lineMap_mem_segment
      constructor <;> linarith [u.property.1])
  · exact Or.inr (by
      rw [referenceArcParameter,if_neg hu]
      apply lineMap_mem_segment
      constructor <;> linarith [u.property.2])

theorem range_referenceArcParameter (straight : Prop) [Decidable straight] :
    Set.range (referenceArcParameter straight)=unitReferenceArc straight := by
  apply Set.Subset.antisymm
  · rintro x ⟨u,rfl⟩
    exact referenceArcParameter_mem straight u
  · intro x hx
    rcases hx with hx | hx
    · rw [segment_eq_image_lineMap] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      refine ⟨⟨v/2,by constructor <;> linarith [hv.1,hv.2]⟩,?_⟩
      rw [referenceArcParameter,if_pos (show v/2 ≤ (1/2 : ℝ) by linarith [hv.2])]
      congr 1
      ring
    · rw [segment_eq_image_lineMap] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      by_cases hv0 : v=0
      · subst v
        refine ⟨⟨1/2,by norm_num⟩,?_⟩
        norm_num [referenceArcParameter]
      · refine ⟨⟨(v+1)/2,by constructor <;> linarith [hv.1,hv.2]⟩,?_⟩
        rw [referenceArcParameter,if_neg (show ¬(v+1)/2 ≤ (1/2 : ℝ) by
          have hvp : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
          linarith)]
        congr 1
        ring

/-- The actual source bend/straight formula is the same two-segment path. -/
theorem referenceArcParameter_eq_bend (straight : Prop) [Decidable straight] (u : UnitArcTime) :
    referenceArcParameter straight u=
      if straight then stripPoint 0 0 (7*(u : ℝ)) else lBend (stripPoint 0 0 (7*(u : ℝ))) := by
  by_cases hs : straight
  · by_cases hu : (u : ℝ) ≤ 1/2
    all_goals ext r; fin_cases r
    all_goals norm_num [referenceArcParameter,hs,hu,AffineMap.lineMap_apply,corePoint,gridCoord,stripPoint]
    all_goals ring
  · by_cases hu : (u : ℝ) ≤ 1/2
    · have hmin : min (7*(u : ℝ)) (7/2)=7*(u : ℝ) := min_eq_left (by linarith)
      have hmax : max (7*(u : ℝ)-7/2) 0=0 := max_eq_right (by linarith)
      ext r
      fin_cases r <;> norm_num [referenceArcParameter,hs,hu,AffineMap.lineMap_apply,
        corePoint,gridCoord,stripPoint,lBend,bendY,bendZ,hmin,hmax] <;> ring
    · have hmin : min (7*(u : ℝ)) (7/2)=(7/2 : ℝ) := min_eq_right (by linarith)
      have hmax : max (7*(u : ℝ)-7/2) 0=7*(u : ℝ)-7/2 := max_eq_left (by linarith)
      ext r
      fin_cases r <;> norm_num [referenceArcParameter,hs,hu,AffineMap.lineMap_apply,
        corePoint,gridCoord,stripPoint,lBend,bendY,bendZ,hmin,hmax] <;> ring

def collarCellHeight (j : Fin 49) (u : UnitArcTime) : CollarHeight :=
  ⟨(j.val : ℝ)+(u : ℝ),by
    have hj0 : (0 : ℝ) ≤ j.val := by positivity
    have hj1 : (j.val : ℝ) ≤ 48 := by exact_mod_cast (show j.val ≤ 48 by omega)
    constructor <;> linarith [u.property.1,u.property.2]⟩

theorem collarAxisParameter_cell_mem (j : Fin 49) (u : UnitArcTime) :
    (collarAxisParameter (collarCellHeight j u) : UnitSpace)∈parameterStrip j := by
  refine ⟨?_,?_,?_,?_⟩
  · change (0 : ℝ)∈Icc (-3/7 : ℝ) (3/7)
    norm_num
  · change (0 : ℝ)∈Icc (-3/7 : ℝ) (3/7)
    norm_num
  · change (j.val : ℝ) ≤ (j.val : ℝ)+(u : ℝ)
    linarith [u.property.1]
  · change (j.val : ℝ)+(u : ℝ) ≤ (j.val : ℝ)+1
    linarith [u.property.2]

private theorem quarterInput_axis (t : Fin 4) (s : ℝ) :
    quarterInput t (stripPoint 0 0 s)=stripPoint 0 0 s := by
  ext r
  fin_cases t <;> fin_cases r <;> norm_num [quarterInput,quarterX,quarterY,stripPoint]

private theorem collar_axis_cell_input (j : Fin 49) (u : UnitArcTime) :
    stripToSource j (collarStretch (collarAxisParameter (collarCellHeight j u)))=
      stripPoint 0 0 (7*(u : ℝ)) := by
  ext r
  fin_cases r <;> norm_num [stripToSource,collarStretch,collarAxisParameter,collarCellHeight,collarJoin,stripPoint] <;> ring

theorem iPhysicalAxis_cell (j : Fin 49) (u : UnitArcTime) :
    iPhysicalAxis (collarCellHeight j u)=
      iChildMap j (referenceArcParameter (UnitStraight iCoreVertices j) u) := by
  change (iCollarCoreHomeomorph (collarAxisParameter (collarCellHeight j u)) : UnitSpace)=_
  rw [iCollarCoreHomeomorph_apply j _ (collarAxisParameter_cell_mem j u),
    iStripMap,collar_axis_cell_input,quarterInput_axis,referenceArcParameter_eq_bend]

theorem lPhysicalAxis_cell (j : Fin 49) (u : UnitArcTime) :
    lPhysicalAxis (collarCellHeight j u)=
      lChildMap j (referenceArcParameter (UnitStraight lCoreVertices j) u) := by
  change (lCollarCoreHomeomorph (collarAxisParameter (collarCellHeight j u)) : UnitSpace)=_
  rw [lCollarCoreHomeomorph_apply j _ (collarAxisParameter_cell_mem j u),
    lStripMap,collar_axis_cell_input,quarterInput_axis,referenceArcParameter_eq_bend]

end RicciVerification.Grushin.Wu
end
