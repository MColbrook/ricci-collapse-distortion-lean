module

public import RicciVerification.GrushinReflectedTubeFrames
public import RicciVerification.GrushinCollarBoxes

/-! Kernel-evaluated exact source data for a possible I-to-L marked transfer.
The L vector reflection swaps and negates Y,Z; it has no translation.
All collar boxes are the ORIGINAL enlarged width25/8, not sampled points.
These certificates and their whole-set bridges supply no transfer map. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

 def reflectLVector (v : GridPoint) : GridPoint := (v.1,-v.2.2,-v.2.1)

 def lNodeNormal (j : Fin 49) (h : Fin 3) (k : Fin 2) : GridPoint :=
  quarterFrame (unitAxis lCoreVertices j 0)
    (if UnitStraight lCoreVertices j then unitAxis lCoreVertices j 1
     else if h=0 then unitAxis lCoreVertices j 1
     else if h=1 then gridSub (unitAxis lCoreVertices j 1) (unitAxis lCoreVertices j 2)
     else gridNeg (unitAxis lCoreVertices j 2)) (lChildTwist j) k

 theorem source_l_reflected_node_points :
    ∀(j : Fin 49)(h : Fin 3),unitPoint lCoreVertices (reverseUnit j) (reverseNode h)=
      reflectLCore (unitPoint lCoreVertices j h) := by decide

 theorem source_l_reflected_node_normals :
    ∀(j : Fin 49)(h : Fin 3)(k : Fin 2),
      lNodeNormal (reverseUnit j) (reverseNode h) k=reflectLVector (lNodeNormal j h k) := by decide

 theorem source_l_reflected_child_kinds :
    ∀j : Fin 49,UnitStraight lCoreVertices (reverseUnit j) ↔ UnitStraight lCoreVertices j := by decide

 theorem source_i_l_initial_child_data :
    ∀j : Fin 49,j.val<24 →
      lChildTwist j=iChildTwist j ∧ (UnitStraight lCoreVertices j ↔ UnitStraight iCoreVertices j) ∧
      ∀h : Fin 3,unitPoint lCoreVertices j h=unitPoint iCoreVertices j h ∧
        unitAxis lCoreVertices j h=unitAxis iCoreVertices j h := by decide

 theorem source_i_initial_collar_wedge :
    ∀j : Fin 49,j.val<24 → ∀a : Fin 2,
      (iCollarBox j a).upper 2≤168 ∧ (iCollarBox j a).upper 1+(iCollarBox j a).upper 2≤194 := by decide

 theorem source_i_collar_cross_cutoff :
    ∀(j : Fin 49)(a : Fin 2)(r : Fin 2),
      -149≤(iCollarBox j a).lower r.castSucc ∧ (iCollarBox j a).upper r.castSucc≤149 := by decide

 theorem iInitialCollar_wedge (j : Fin 49) (hj : j.val<24)
    {q : UnitSpace} (hq : q∈iCollarChild j) : q 2≤3 ∧ q 1+q 2≤7/2-1/28 := by
  rw [iCollarChild_eq_boxes] at hq
  obtain ⟨a,ha⟩ : ∃a : Fin 2,q∈scaledIntegerBox 56 (iCollarBox j a) := by
    rcases hq with hq | hq
    · exact ⟨0,hq⟩
    · exact ⟨1,hq⟩
  have hd := source_i_initial_collar_wedge j hj a
  have hz : ((iCollarBox j a).upper 2 : ℝ)≤168 := by exact_mod_cast hd.1
  have hyz : ((iCollarBox j a).upper 1 : ℝ)+((iCollarBox j a).upper 2 : ℝ)≤194 := by
    exact_mod_cast hd.2
  exact ⟨by linarith [(ha 2).2],by linarith [(ha 1).2,(ha 2).2]⟩

 theorem iCollarChild_cross_cutoff (j : Fin 49) {q : UnitSpace} (hq : q∈iCollarChild j) :
    |q 0|≤8/3 ∧ |q 1|≤8/3 := by
  rw [iCollarChild_eq_boxes] at hq
  obtain ⟨a,ha⟩ : ∃a : Fin 2,q∈scaledIntegerBox 56 (iCollarBox j a) := by
    rcases hq with hq | hq
    · exact ⟨0,hq⟩
    · exact ⟨1,hq⟩
  have hb (r : Fin 2) : |q r.castSucc|≤8/3 := by
    have hl : (-149 : ℝ)≤(iCollarBox j a).lower r.castSucc := by
      exact_mod_cast (source_i_collar_cross_cutoff j a r).1
    have hu : ((iCollarBox j a).upper r.castSucc : ℝ)≤149 := by
      exact_mod_cast (source_i_collar_cross_cutoff j a r).2
    exact abs_le.mpr ⟨by linarith [(ha r.castSucc).1],by linarith [(ha r.castSucc).2]⟩
  exact ⟨hb 0,hb 1⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_l_reflected_node_points
#print axioms RicciVerification.Grushin.Wu.source_l_reflected_node_normals
#print axioms RicciVerification.Grushin.Wu.source_l_reflected_child_kinds
#print axioms RicciVerification.Grushin.Wu.source_i_l_initial_child_data
#print axioms RicciVerification.Grushin.Wu.source_i_initial_collar_wedge
#print axioms RicciVerification.Grushin.Wu.source_i_collar_cross_cutoff
#print axioms RicciVerification.Grushin.Wu.iInitialCollar_wedge
#print axioms RicciVerification.Grushin.Wu.iCollarChild_cross_cutoff
