module

public import RicciVerification.GrushinDirectedMcShane
public import RicciVerification.GrushinAnnulusCylinder

/-! The actual directed cost for a monotone vertical extension in Euclidean R3.
The horizontal term uses the genuine Euclidean plane distance. Generic
extension conclusions retain the complete prescribed-data inequality as an
explicit hypothesis; actual physical tube data are not supplied here. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

def directedHeightCost (x y : ThreeSpace) : ℝ :=
  dist (crossCoordinates x) (crossCoordinates y)+max (x 2-y 2) 0

 theorem directedHeightCost_self (x : ThreeSpace) : directedHeightCost x x=0 := by
  simp [directedHeightCost]

 theorem directedHeightCost_nonneg (x y : ThreeSpace) : 0≤directedHeightCost x y :=
  add_nonneg dist_nonneg (le_max_right _ _)

 theorem directedHeightCost_triangle (x y z : ThreeSpace) :
    directedHeightCost x z≤directedHeightCost x y+directedHeightCost y z := by
  have ht := dist_triangle (crossCoordinates x) (crossCoordinates y) (crossCoordinates z)
  have hz : max (x 2-z 2) 0≤max (x 2-y 2) 0+max (y 2-z 2) 0 := by
    apply max_le
    · linarith [le_max_left (x 2-y 2) 0,le_max_left (y 2-z 2) 0]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  unfold directedHeightCost
  linarith

 theorem directedHeightCost_le_two_dist (x y : ThreeSpace) :
    directedHeightCost x y≤2*dist x y := by
  have hc := crossCoordinates_dist_le x y
  have hz := coordinate_abs_sub_le_dist x y 2
  have hp : max (x 2-y 2) 0≤dist x y :=
    max_le ((le_abs_self _).trans hz) dist_nonneg
  unfold directedHeightCost
  linarith

 theorem directedHeightCost_zero_below {x y : ThreeSpace}
    (hxy : crossCoordinates x=crossCoordinates y) (hz : x 2≤y 2) :
    directedHeightCost x y=0 := by
  rw [directedHeightCost,hxy,dist_self,max_eq_right (sub_nonpos.mpr hz),add_zero]

 theorem directedHeightCost_mono_query {x y : ThreeSpace}
    (hxy : crossCoordinates x=crossCoordinates y) (hz : x 2≤y 2) (p : ThreeSpace) :
    directedHeightCost x p≤directedHeightCost y p := by
  unfold directedHeightCost
  rw [hxy]
  exact add_le_add (le_refl _) (max_le_max (sub_le_sub_right hz (p 2)) (le_refl 0))

variable {S : Set ThreeSpace} [Nonempty S] (K : NNReal) (f : S→ℝ)

 theorem directedHeightExtension_on
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*directedHeightCost x y) (p : S) :
    directedMcShane directedHeightCost K f p=f p :=
  directedMcShane_on _ K f directedHeightCost_self directedHeightCost_triangle hf p

 theorem directedHeightExtension_lipschitz
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*directedHeightCost x y) :
    LipschitzWith (K*2) (directedMcShane directedHeightCost K f) :=
  directedMcShane_lipschitz _ K 2 f directedHeightCost_triangle hf directedHeightCost_le_two_dist

/-- The extension is ordered along every genuine physical vertical line. -/
theorem directedHeightExtension_vertical_mono
    (hf : ∀x y : S,f x-f y≤(K : ℝ)*directedHeightCost x y) {x y : ThreeSpace}
    (hxy : crossCoordinates x=crossCoordinates y) (hz : x 2≤y 2) :
    directedMcShane directedHeightCost K f x≤directedMcShane directedHeightCost K f y := by
  have h := directedMcShane_directed directedHeightCost K f directedHeightCost_triangle hf x y
  rw [directedHeightCost_zero_below hxy hz,mul_zero] at h
  linarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.directedHeightCost_self
#print axioms RicciVerification.Grushin.Wu.directedHeightCost_nonneg
#print axioms RicciVerification.Grushin.Wu.directedHeightCost_triangle
#print axioms RicciVerification.Grushin.Wu.directedHeightCost_le_two_dist
#print axioms RicciVerification.Grushin.Wu.directedHeightCost_zero_below
#print axioms RicciVerification.Grushin.Wu.directedHeightCost_mono_query
#print axioms RicciVerification.Grushin.Wu.directedHeightExtension_on
#print axioms RicciVerification.Grushin.Wu.directedHeightExtension_lipschitz
#print axioms RicciVerification.Grushin.Wu.directedHeightExtension_vertical_mono
