module

public import RicciVerification.GrushinRoundPairChainAlgebra

/-! A genuine target upper estimate from three controlled source legs.
The radial source norm is1-Lipschitz for the actual Euclidean metric.
Zero source legs imply equal actual map values, without an injectivity
premise. This is a conditional chain lemma, not a global pair theorem. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolid_cross_norm_le_norm_add_dist (q p : roundSolidCylinder) :
    ‖crossCoordinates (q : UnitSpace)‖≤‖crossCoordinates (p : UnitSpace)‖+dist (q : UnitSpace) (p : UnitSpace) := by
  have h := norm_sub_norm_le (crossCoordinates (q : UnitSpace)) (crossCoordinates (p : UnitSpace))
  rw [←dist_eq_norm] at h
  linarith only [h,crossCoordinates_dist_le (q : UnitSpace) (p : UnitSpace)]

 theorem roundSolidPairWeight_dist_le (q p : roundSolidCylinder) :
    dist (q : UnitSpace) (p : UnitSpace)≤roundSolidPairWeight q p := by
  unfold roundSolidPairWeight
  linarith only [norm_nonneg (crossCoordinates (q : UnitSpace)),norm_nonneg (crossCoordinates (p : UnitSpace))]

 theorem roundSolidLimit_chain_three_upper (K : ℝ) (hK : 0≤K) (k : Bool)
    (q a b p : roundSolidCylinder)
    (h₁ : RoundSolidPairBounds K k q a) (h₂ : RoundSolidPairBounds K k a b)
    (h₃ : RoundSolidPairBounds K k b p)
    (hd₁ : dist (q : UnitSpace) (a : UnitSpace)≤dist (q : UnitSpace) (p : UnitSpace))
    (hd₂ : dist (a : UnitSpace) (b : UnitSpace)≤dist (q : UnitSpace) (p : UnitSpace))
    (hd₃ : dist (b : UnitSpace) (p : UnitSpace)≤dist (q : UnitSpace) (p : UnitSpace)) :
    roundSolidPairWeight q p*(dist (roundSolidLimit k q) (roundSolidLimit k p))^2≤
      54*K*(dist (q : UnitSpace) (p : UnitSpace))^2 := by
  have hz : ∀u v : roundSolidCylinder,dist (u : UnitSpace) (v : UnitSpace)=0 →
      dist (roundSolidLimit k u) (roundSolidLimit k v)=0 := by
    intro u v hh
    have heq : u=v := Subtype.ext (dist_eq_zero.mp hh)
    rw [heq,dist_self]
  have hRr : roundSolidPairWeight q p≤2*‖crossCoordinates (q : UnitSpace)‖+
      2*dist (q : UnitSpace) (p : UnitSpace) := by
    have h := roundSolid_cross_norm_le_norm_add_dist p q
    rw [dist_comm (p : UnitSpace) (q : UnitSpace)] at h
    unfold roundSolidPairWeight
    linarith only [h]
  have hw₁ : ‖crossCoordinates (q : UnitSpace)‖≤roundSolidPairWeight q a+
      dist (q : UnitSpace) (p : UnitSpace) := by
    unfold roundSolidPairWeight
    linarith only [norm_nonneg (crossCoordinates (a : UnitSpace)),
      dist_nonneg (x:=(q : UnitSpace)) (y:=(a : UnitSpace)),dist_nonneg (x:=(q : UnitSpace)) (y:=(p : UnitSpace))]
  have hw₂ : ‖crossCoordinates (q : UnitSpace)‖≤roundSolidPairWeight a b+
      dist (q : UnitSpace) (p : UnitSpace) := by
    have h := roundSolid_cross_norm_le_norm_add_dist q a
    unfold roundSolidPairWeight
    linarith only [h,hd₁,norm_nonneg (crossCoordinates (b : UnitSpace)),dist_nonneg (x:=(a : UnitSpace)) (y:=(b : UnitSpace))]
  have hw₃ : ‖crossCoordinates (q : UnitSpace)‖≤roundSolidPairWeight b p+
      dist (q : UnitSpace) (p : UnitSpace) := by
    have h := roundSolid_cross_norm_le_norm_add_dist q p
    unfold roundSolidPairWeight
    linarith only [h,norm_nonneg (crossCoordinates (b : UnitSpace)),dist_nonneg (x:=(b : UnitSpace)) (y:=(p : UnitSpace))]
  have hleg (u v : roundSolidCylinder)
      (hd : dist (u : UnitSpace) (v : UnitSpace)≤dist (q : UnitSpace) (p : UnitSpace))
      (hw : ‖crossCoordinates (q : UnitSpace)‖≤roundSolidPairWeight u v+dist (q : UnitSpace) (p : UnitSpace))
      (hu : RoundSolidPairBounds K k u v) :
      roundSolidPairWeight q p*(dist (roundSolidLimit k u) (roundSolidLimit k v))^2≤
        6*K*(dist (q : UnitSpace) (p : UnitSpace))^2 := by
    exact weighted_leg_upper_global K ‖crossCoordinates (q : UnitSpace)‖
      (dist (q : UnitSpace) (p : UnitSpace)) (roundSolidPairWeight q p)
      (dist (u : UnitSpace) (v : UnitSpace)) (roundSolidPairWeight u v)
      (dist (roundSolidLimit k u) (roundSolidLimit k v)) hK (norm_nonneg _) dist_nonneg dist_nonneg
      (roundSolidPairWeight_nonneg q p) (roundSolidPairWeight_dist_le u v) hd hw hRr hu.2 (hz u v)
  have ht : dist (roundSolidLimit k q) (roundSolidLimit k p)≤
      dist (roundSolidLimit k q) (roundSolidLimit k a)+dist (roundSolidLimit k a) (roundSolidLimit k b)+
        dist (roundSolidLimit k b) (roundSolidLimit k p) := by
    linarith only [dist_triangle (roundSolidLimit k q) (roundSolidLimit k a) (roundSolidLimit k p),
      dist_triangle (roundSolidLimit k a) (roundSolidLimit k b) (roundSolidLimit k p)]
  exact weighted_chain_three_upper_sq K (roundSolidPairWeight q p) (dist (q : UnitSpace) (p : UnitSpace))
    (dist (roundSolidLimit k q) (roundSolidLimit k a)) (dist (roundSolidLimit k a) (roundSolidLimit k b))
    (dist (roundSolidLimit k b) (roundSolidLimit k p)) (dist (roundSolidLimit k q) (roundSolidLimit k p))
    (roundSolidPairWeight_nonneg q p) dist_nonneg (by positivity) ht
    (hleg q a hd₁ hw₁ h₁) (hleg a b hd₂ hw₂ h₂) (hleg b p hd₃ hw₃ h₃)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolid_cross_norm_le_norm_add_dist
#print axioms RicciVerification.Grushin.Wu.roundSolidPairWeight_dist_le
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_chain_three_upper
