module

public import RicciVerification.GrushinDirectedHeightCost

/-! Passing from actual vertical order and Euclidean Lipschitz continuity to
an ordered-pair directed bound. Orthogonal coordinate joins use the genuine
L2 metric. No source-specific compatibility condition is postulated here. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

 theorem dist_joinCrossHeight_same_height (u v : CrossSpace) (z : ℝ) :
    dist (joinCrossHeight u z) (joinCrossHeight v z)=dist u v := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_cross_height,crossCoordinates_joinCrossHeight,crossCoordinates_joinCrossHeight]
  change (dist u v)^2+(z-z)^2=(dist u v)^2
  ring

 theorem dist_joinCrossHeight_same_cross (u : CrossSpace) (z w : ℝ) :
    dist (joinCrossHeight u z) (joinCrossHeight u w)=|z-w| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_sq_cross_height,crossCoordinates_joinCrossHeight,crossCoordinates_joinCrossHeight,dist_self]
  change (0 : ℝ)^2+(z-w)^2=|z-w|^2
  rw [sq_abs]
  ring

/-- A global scalar Lipschitz bound and order on physical vertical lines
imply the stronger directed-cost inequality for every ordered pair. -/
theorem vertical_mono_lipschitz_directed {f : ThreeSpace→ℝ} {K : NNReal}
    (hLip : LipschitzWith K f)
    (hMono : ∀{x y : ThreeSpace},crossCoordinates x=crossCoordinates y → x 2≤y 2 → f x≤f y)
    (x y : ThreeSpace) : f x-f y≤(K : ℝ)*directedHeightCost x y := by
  let p := joinCrossHeight (crossCoordinates y) (x 2)
  have hxp : dist x p=dist (crossCoordinates x) (crossCoordinates y) := by
    have h := dist_joinCrossHeight_same_height (crossCoordinates x) (crossCoordinates y) (x 2)
    rw [joinCrossHeight_crossCoordinates] at h
    exact h
  have hpy : dist p y=|x 2-y 2| := by
    have h := dist_joinCrossHeight_same_cross (crossCoordinates y) (x 2) (y 2)
    rw [joinCrossHeight_crossCoordinates] at h
    exact h
  have h1 := hLip.dist_le_mul x p
  rw [Real.dist_eq,hxp] at h1
  have h1' := (abs_le.mp h1).2
  unfold directedHeightCost
  by_cases hz : x 2≤y 2
  · have hm : f p≤f y := hMono (crossCoordinates_joinCrossHeight _ _) hz
    rw [max_eq_right (sub_nonpos.mpr hz),add_zero]
    linarith
  · have h2 := hLip.dist_le_mul p y
    rw [Real.dist_eq,hpy,abs_of_nonneg (show 0≤x 2-y 2 by linarith)] at h2
    have h2' := (abs_le.mp h2).2
    rw [max_eq_left (show 0≤x 2-y 2 by linarith)]
    nlinarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.dist_joinCrossHeight_same_height
#print axioms RicciVerification.Grushin.Wu.dist_joinCrossHeight_same_cross
#print axioms RicciVerification.Grushin.Wu.vertical_mono_lipschitz_directed
