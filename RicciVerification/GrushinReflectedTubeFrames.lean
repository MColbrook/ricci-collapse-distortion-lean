module

public import RicciVerification.GrushinReflectedCores
public import RicciVerification.GrushinStripMaps

/-! Actual same-label transverse node-frame reflection certificates for the
ORIGINAL I-tube parameterization. The entry, midpoint and exit normals use
the printed bilinear bend and the actual49-entry quarter-twist table.
These integer predicates are ordinary kernel decide, not native execution.
They are node/frame suppliers only: the universal real strip identity and
marked-framing/shell consequences require separate proved bridges. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def reverseNode (h : Fin 3) : Fin 3 := ⟨2-h.val,by omega⟩

def reflectIVector (v : GridPoint) : GridPoint := (v.1,v.2.1,-v.2.2)

/-- The actual transverse normal coefficients at reference heights0,7/2,7.
At a bent midpoint the second normal is outgoing minus incoming. -/
def iNodeNormal (j : Fin 49) (h : Fin 3) (k : Fin 2) : GridPoint :=
  quarterFrame (unitAxis iCoreVertices j 0)
    (if UnitStraight iCoreVertices j then unitAxis iCoreVertices j 1
     else if h=0 then unitAxis iCoreVertices j 1
     else if h=1 then gridSub (unitAxis iCoreVertices j 1) (unitAxis iCoreVertices j 2)
     else gridNeg (unitAxis iCoreVertices j 2)) (iChildTwist j) k

 theorem reverseNode_reverseNode (h : Fin 3) : reverseNode (reverseNode h)=h := by
  apply Fin.ext
  dsimp [reverseNode]
  omega

 theorem source_i_reflected_node_points :
    ∀(j : Fin 49)(h : Fin 3),unitPoint iCoreVertices (reverseUnit j) (reverseNode h)=
      reflectICore (unitPoint iCoreVertices j h) := by decide

/-- SAME transverse label k, not an inverse or conjugated frame label. -/
theorem source_i_reflected_node_normals :
    ∀(j : Fin 49)(h : Fin 3)(k : Fin 2),
      iNodeNormal (reverseUnit j) (reverseNode h) k=reflectIVector (iNodeNormal j h k) := by decide

 theorem source_i_reflected_child_kinds :
    ∀j : Fin 49,UnitStraight iCoreVertices (reverseUnit j) ↔ UnitStraight iCoreVertices j := by decide

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.reverseNode_reverseNode
#print axioms RicciVerification.Grushin.Wu.source_i_reflected_node_points
#print axioms RicciVerification.Grushin.Wu.source_i_reflected_node_normals
#print axioms RicciVerification.Grushin.Wu.source_i_reflected_child_kinds
