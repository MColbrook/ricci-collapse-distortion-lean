module

public import RicciVerification.GrushinChildAxes
public import RicciVerification.GrushinBendGeometry

/-! Finite signed transverse-frame seams for actual source child maps.
The 49-entry twist tables were proposed externally, but every source axis,
shared endpoint and complete seam condition below is rechecked in the Lean
kernel. These data are not an assumed glued homeomorphism. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def gridNeg (a : GridPoint) : GridPoint := (-a.1,-a.2.1,-a.2.2)

def quarterFrame (X Y : GridPoint) (t : Fin 4) (k : Fin 2) : GridPoint :=
  if k=0 then ![X,Y,gridNeg X,gridNeg Y] t else ![Y,gridNeg X,gridNeg Y,X] t

def twistedEntryAxis (xs : List GridPoint) (j : Fin 49) (t : Fin 4) (k : Fin 2) : GridPoint :=
  quarterFrame (unitAxis xs j 0) (unitAxis xs j 1) t k

def twistedExitAxis (xs : List GridPoint) (j : Fin 49) (t : Fin 4) (k : Fin 2) : GridPoint :=
  quarterFrame (unitAxis xs j 0)
    (if UnitStraight xs j then unitAxis xs j 1 else gridNeg (unitAxis xs j 2)) t k

def iChildTwist : Fin 49→Fin 4 := ![0,0,3,2,3,2,2,3,2,2,2,3,2,2,2,0,3,0,0,0,3,0,3,0,1,0,3,2,3,2,2,2,3,2,2,2,0,3,0,0,0,3,0,0,3,0,3,0,0]

def lChildTwist : Fin 49→Fin 4 := ![0,0,3,2,3,2,2,3,2,2,2,3,2,2,2,0,3,0,0,0,3,0,3,0,1,0,3,2,3,1,1,1,3,2,2,2,0,3,1,1,1,3,0,0,3,3,3,0,2]

theorem source_twisted_child_seams :
    (∀(j : Fin 48)(k : Fin 2),twistedEntryAxis iCoreVertices j.succ (iChildTwist j.succ) k=
      twistedExitAxis iCoreVertices j.castSucc (iChildTwist j.castSucc) k) ∧
    (∀(j : Fin 48)(k : Fin 2),twistedEntryAxis lCoreVertices j.succ (lChildTwist j.succ) k=
      twistedExitAxis lCoreVertices j.castSucc (lChildTwist j.castSucc) k) := by decide

theorem source_child_endpoint_match :
    (∀j : Fin 48,unitPoint iCoreVertices j.castSucc 2=unitPoint iCoreVertices j.succ 0) ∧
    (∀j : Fin 48,unitPoint lCoreVertices j.castSucc 2=unitPoint lCoreVertices j.succ 0) := by decide

def quarterX (t : Fin 4) (a b : ℝ) : ℝ := ![a,-b,-a,b] t
def quarterY (t : Fin 4) (a b : ℝ) : ℝ := ![b,a,-b,-a] t

/-- The actual real coordinate formula for every proposed quarter turn. -/
theorem quarterFrame_real (X Y : GridPoint) (t : Fin 4) (a b : ℝ) (r : Fin 3) :
    quarterX t a b*(gridCoord X r : ℝ)+quarterY t a b*(gridCoord Y r : ℝ)=
      a*(gridCoord (quarterFrame X Y t 0) r : ℝ)+
        b*(gridCoord (quarterFrame X Y t 1) r : ℝ) := by
  fin_cases t <;> fin_cases r <;>
    norm_num [quarterX,quarterY,quarterFrame,gridNeg,gridCoord] <;> push_cast <;> ring

end RicciVerification.Grushin.Wu
end
