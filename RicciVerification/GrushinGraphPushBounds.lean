module

public import RicciVerification.GrushinSquarePush
public import RicciVerification.GrushinAnnulusCylinder

/-! The genuine three-dimensional height-preserving graph push.
Both metric bounds use the actual Euclidean L2 metric and include changes
of the displacement with height. Surjectivity is proved separately in
each complete transverse plane. No tube-shape or framing assertion is used. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

def graphPush (v : ℝ→CrossSpace) (q : ThreeSpace) : ThreeSpace :=
  joinCrossHeight (push squarePushGauge (v (q 2)) (crossCoordinates q)) (q 2)

@[simp] theorem graphPush_height (v : ℝ→CrossSpace) (q : ThreeSpace) :
    graphPush v q 2=q 2 := rfl

@[simp] theorem graphPush_cross (v : ℝ→CrossSpace) (q : ThreeSpace) :
    crossCoordinates (graphPush v q)=push squarePushGauge (v (q 2)) (crossCoordinates q) :=
  crossCoordinates_joinCrossHeight _ _

 theorem graphPush_dist_upper {v : ℝ→CrossSpace} {K : NNReal}
    (hLip : LipschitzWith K v) (hn : ∀z,‖v z‖≤6) (x y : ThreeSpace) :
    dist (graphPush v x) (graphPush v y)≤(8+(K : ℝ))*dist x y := by
  have h := dist_le_cross_add_height (graphPush v x) (graphPush v y)
  rw [graphPush_cross,graphPush_cross,graphPush_height,graphPush_height] at h
  have ht := dist_triangle (push squarePushGauge (v (x 2)) (crossCoordinates x))
    (push squarePushGauge (v (x 2)) (crossCoordinates y))
    (push squarePushGauge (v (y 2)) (crossCoordinates y))
  have hf := squarePush_dist_upper (hn (x 2)) (crossCoordinates x) (crossCoordinates y)
  have hp := push_parameter_dist squarePushGauge_nonneg (v (x 2)) (v (y 2)) (crossCoordinates y)
  have hl := hLip.dist_le_mul (x 2) (y 2)
  rw [Real.dist_eq] at hl
  have hc := mul_le_mul_of_nonneg_left (crossCoordinates_dist_le x y) (by norm_num : (0 : ℝ)≤7)
  have hz := coordinate_abs_sub_le_dist x y 2
  have hzk := mul_le_mul_of_nonneg_left hz K.coe_nonneg
  nlinarith

 theorem graphPush_dist_lower {v : ℝ→CrossSpace} {K : NNReal} {a : ℝ}
    (hLip : LipschitzWith K v) (ha : a<1) (hg : ∀z,crossGauge (v z)≤3*a)
    (hn : ∀z,‖v z‖≤6) (x y : ThreeSpace) :
    dist x y≤((1+6/(1-a))*(1+(K : ℝ))+1)*dist (graphPush v x) (graphPush v y) := by
  let B : ℝ := 1+6/(1-a)
  have hB : 0≤B := by dsimp [B]; positivity
  have hf := squarePush_dist_lower ha (hg (x 2)) (hn (x 2)) (crossCoordinates x) (crossCoordinates y)
  have ht := dist_triangle (push squarePushGauge (v (x 2)) (crossCoordinates x))
    (push squarePushGauge (v (y 2)) (crossCoordinates y))
    (push squarePushGauge (v (x 2)) (crossCoordinates y))
  have hp := push_parameter_dist squarePushGauge_nonneg (v (y 2)) (v (x 2)) (crossCoordinates y)
  have hl : dist (v (y 2)) (v (x 2))≤(K : ℝ)*|x 2-y 2| := by
    simpa only [Real.dist_eq,abs_sub_comm] using hLip.dist_le_mul (y 2) (x 2)
  have hpair : dist (push squarePushGauge (v (x 2)) (crossCoordinates x))
      (push squarePushGauge (v (x 2)) (crossCoordinates y))≤
      dist (crossCoordinates (graphPush v x)) (crossCoordinates (graphPush v y))+(K : ℝ)*|x 2-y 2| := by
    rw [graphPush_cross,graphPush_cross]
    linarith
  have hcross : dist (crossCoordinates x) (crossCoordinates y)≤
      B*(dist (graphPush v x) (graphPush v y)+(K : ℝ)*dist (graphPush v x) (graphPush v y)) := by
    calc
      _ ≤ B*dist (push squarePushGauge (v (x 2)) (crossCoordinates x))
          (push squarePushGauge (v (x 2)) (crossCoordinates y)) := hf
      _ ≤ B*(dist (crossCoordinates (graphPush v x)) (crossCoordinates (graphPush v y))+
          (K : ℝ)*|x 2-y 2|) := mul_le_mul_of_nonneg_left hpair hB
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply add_le_add (crossCoordinates_dist_le _ _)
        apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
        simpa only [graphPush_height] using coordinate_abs_sub_le_dist (graphPush v x) (graphPush v y) 2
  have hz : |x 2-y 2|≤dist (graphPush v x) (graphPush v y) := by
    simpa only [graphPush_height] using coordinate_abs_sub_le_dist (graphPush v x) (graphPush v y) 2
  have h := dist_le_cross_add_height x y
  dsimp [B] at hcross
  nlinarith

 theorem graphPush_lipschitz {v : ℝ→CrossSpace} {K : NNReal}
    (hLip : LipschitzWith K v) (hn : ∀z,‖v z‖≤6) :
    LipschitzWith (8+K) (graphPush v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_add,NNReal.coe_ofNat] using graphPush_dist_upper hLip hn x y

/-- Actual surjectivity of the global map, with the original height retained. -/
theorem graphPush_surjective {v : ℝ→CrossSpace} {a : ℝ} (ha : a<1)
    (hg : ∀z,crossGauge (v z)≤3*a) : Function.Surjective (graphPush v) := by
  intro y
  let H := squarePushHomeomorph (v (y 2)) ha (hg (y 2))
  refine ⟨joinCrossHeight (H.symm (crossCoordinates y)) (y 2),?_⟩
  have hh : push squarePushGauge (v (y 2)) (H.symm (crossCoordinates y))=crossCoordinates y := by
    rw [←squarePushHomeomorph_apply (v (y 2)) ha (hg (y 2))]
    exact H.apply_symm_apply _
  change joinCrossHeight (push squarePushGauge (v (y 2))
    (crossCoordinates (joinCrossHeight (H.symm (crossCoordinates y)) (y 2)))) (y 2)=y
  rw [crossCoordinates_joinCrossHeight,hh]
  exact joinCrossHeight_crossCoordinates y

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.graphPush_height
#print axioms RicciVerification.Grushin.Wu.graphPush_cross
#print axioms RicciVerification.Grushin.Wu.graphPush_dist_upper
#print axioms RicciVerification.Grushin.Wu.graphPush_dist_lower
#print axioms RicciVerification.Grushin.Wu.graphPush_lipschitz
#print axioms RicciVerification.Grushin.Wu.graphPush_surjective
