module

public import RicciVerification.GrushinRoundSolidCylinder
public import RicciVerification.GrushinFiniteLRoundShellBoundary

/-! Literal I/L prototype parents, actual finite shell values, original
child maps/twists and their paid range and Euclidean bounds. These data
will define an actual coupled refinement; no infinite map is a premise. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 def roundPrototypeParent (k : Bool) : Set UnitSpace := if k then lBlock else iBlock

 def roundPrototypeShell (k : Bool) (q : roundAnnulusCylinder) : UnitSpace :=
    if k then (lFiniteRoundShellHomeomorph q : UnitSpace) else (iFiniteRoundShellHomeomorph q : UnitSpace)

 def roundPrototypeChild (k : Bool) (j : Fin 49) (q : UnitSpace) : UnitSpace :=
    if k then lChildMap j q else iChildMap j q

 def roundPrototypeStraight (k : Bool) (j : Fin 49) : Prop :=
    if k then UnitStraight lCoreVertices j else UnitStraight iCoreVertices j

 def roundPrototypeTwist (k : Bool) (j : Fin 49) : Fin 4 :=
    if k then lChildTwist j else iChildTwist j

 theorem roundPrototypeParent_closed (k : Bool) : IsClosed (roundPrototypeParent k) := by
  cases k
  · exact iBlock_isClosed
  · exact lBlock_isClosed

 theorem roundPrototypeParent_zero (k : Bool) : (0 : UnitSpace)∈roundPrototypeParent k := by
  cases k <;> norm_num [roundPrototypeParent,iBlock,lBlock]

 theorem roundPrototypeParent_norm {k : Bool} {q : UnitSpace} (hq : q∈roundPrototypeParent k) : ‖q‖≤14 := by
  have hd := dist_le_coordinate_abs_sum q 0
  simp only [dist_zero_right,PiLp.zero_apply,sub_zero] at hd
  cases k
  · change q∈iBlock at hq
    have h0 := abs_le.mpr hq.1
    have h1 := abs_le.mpr hq.2.1
    have h2 : |q 2|≤7 := abs_le.mpr ⟨by linarith only [hq.2.2.1],hq.2.2.2⟩
    linarith only [hd,h0,h1,h2]
  · change q∈lBlock at hq
    rcases hq with h | h
    · have h0 := abs_le.mpr h.1
      have h1 := abs_le.mpr h.2.1
      have h2 : |q 2|≤13/2 := abs_le.mpr ⟨by linarith only [h.2.2.1],h.2.2.2⟩
      linarith only [hd,h0,h1,h2]
    · have h0 := abs_le.mpr h.1
      have h1 : |q 1|≤7/2 := abs_le.mpr ⟨by linarith only [h.2.1.1],h.2.1.2⟩
      have h2 : |q 2|≤13/2 := abs_le.mpr ⟨by linarith only [h.2.2.1],h.2.2.2⟩
      linarith only [hd,h0,h1,h2]

 theorem roundPrototypeShell_mem (k : Bool) (q : roundAnnulusCylinder) :
    roundPrototypeShell k q∈roundPrototypeParent k := by
  cases k
  · exact iBlock_isClosed.closure_subset (closure_mono Set.sdiff_subset (iFiniteRoundShellHomeomorph q).property)
  · exact lBlock_isClosed.closure_subset (closure_mono Set.sdiff_subset (lFiniteRoundShellHomeomorph q).property)

 theorem roundPrototypeChild_dist (k : Bool) (j : Fin 49) (p q : UnitSpace) :
    dist (roundPrototypeChild k j p) (roundPrototypeChild k j q)=dist p q/7 := by
  cases k
  · exact iChildMap_dist j p q
  · exact lChildMap_dist j p q

 theorem roundPrototypeChild_mem (k : Bool) (j : Fin 49) {q : UnitSpace}
    (hq : q∈(if roundPrototypeStraight k j then iBlock else lBlock : Set UnitSpace)) :
    roundPrototypeChild k j q∈roundPrototypeParent k := by
  classical
  cases k
  · apply iChildBlock_subset_parent j
    apply Set.mem_image_of_mem
    by_cases hs : UnitStraight iCoreVertices j <;> simpa [roundPrototypeStraight,hs] using hq
  · apply lChildBlock_subset_parent j
    apply Set.mem_image_of_mem
    by_cases hs : UnitStraight lCoreVertices j <;> simpa [roundPrototypeStraight,hs] using hq

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundPrototypeParent
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell
#print axioms RicciVerification.Grushin.Wu.roundPrototypeChild
#print axioms RicciVerification.Grushin.Wu.roundPrototypeStraight
#print axioms RicciVerification.Grushin.Wu.roundPrototypeTwist
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParent_closed
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParent_zero
#print axioms RicciVerification.Grushin.Wu.roundPrototypeParent_norm
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_mem
#print axioms RicciVerification.Grushin.Wu.roundPrototypeChild_dist
#print axioms RicciVerification.Grushin.Wu.roundPrototypeChild_mem
