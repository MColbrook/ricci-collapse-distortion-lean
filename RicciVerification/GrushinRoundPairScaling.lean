module

public import RicciVerification.GrushinRoundCapBoundaryUpper

/-! Exact similarity transport of true squared pair bounds. Source
children scale by1/49, while actual target children scale by1/7.
Bent children retain their source quarter turn. These definitions use
Euclidean distances; no weighted length metric is substituted for them. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 def roundSolidPairWeight (q p : roundSolidCylinder) : ℝ :=
    ‖crossCoordinates (q : UnitSpace)‖+‖crossCoordinates (p : UnitSpace)‖+
      dist (q : UnitSpace) (p : UnitSpace)

 def RoundSolidPairBounds (K : ℝ) (k : Bool) (q p : roundSolidCylinder) : Prop :=
    (dist (q : UnitSpace) (p : UnitSpace))^2≤
        K*roundSolidPairWeight q p*(dist (roundSolidLimit k q) (roundSolidLimit k p))^2 ∧
      roundSolidPairWeight q p*(dist (roundSolidLimit k q) (roundSolidLimit k p))^2≤
        K*(dist (q : UnitSpace) (p : UnitSpace))^2

 theorem roundSolidPairWeight_nonneg (q p : roundSolidCylinder) : 0≤roundSolidPairWeight q p :=
    add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) dist_nonneg

 theorem quarterRoundSolidHomeomorph_dist (t : Fin 4) (q p : roundSolidCylinder) :
    dist (quarterRoundSolidHomeomorph t q : UnitSpace) (quarterRoundSolidHomeomorph t p : UnitSpace)=
      dist (q : UnitSpace) (p : UnitSpace) := by
  rw [quarterRoundSolidHomeomorph_apply,quarterRoundSolidHomeomorph_apply,quarterInput_dist]

 theorem roundSolidPairWeight_quarter (t : Fin 4) (q p : roundSolidCylinder) :
    roundSolidPairWeight (quarterRoundSolidHomeomorph t q) (quarterRoundSolidHomeomorph t p)=
      roundSolidPairWeight q p := by
  unfold roundSolidPairWeight
  rw [quarterRoundSolidHomeomorph_cross_norm,quarterRoundSolidHomeomorph_cross_norm,
    quarterRoundSolidHomeomorph_dist]

 theorem roundSolidPairWeight_sourceChild (j : Fin 49) (q p : roundSolidCylinder) :
    roundSolidPairWeight (roundSolidSourceChild j q) (roundSolidSourceChild j p)=
      roundSolidPairWeight q p/49 := by
  unfold roundSolidPairWeight
  rw [roundSolidSourceChild_cross_norm,roundSolidSourceChild_cross_norm,
    roundSolidSourceChild_apply,roundSolidSourceChild_apply,roundSourceChildMap_dist]
  ring

 theorem roundSolidPairBounds_sourceChild (K : ℝ) (k : Bool) (j : Fin 49) (q p : roundSolidCylinder)
    (h : if roundPrototypeStraight k j then RoundSolidPairBounds K false q p
      else RoundSolidPairBounds K true (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) q)
        (quarterRoundSolidHomeomorph (roundPrototypeTwist k j) p)) :
    RoundSolidPairBounds K k (roundSolidSourceChild j q) (roundSolidSourceChild j p) := by
  unfold RoundSolidPairBounds
  rw [roundSolidPairWeight_sourceChild,roundSolidSourceChild_apply,roundSolidSourceChild_apply,
    roundSourceChildMap_dist,roundSolidLimit_child_pair_dist]
  by_cases hs : roundPrototypeStraight k j
  · simp only [hs,ite_true] at h ⊢
    unfold RoundSolidPairBounds at h
    constructor <;> nlinarith only [h.1,h.2]
  · simp only [hs,ite_false] at h ⊢
    unfold RoundSolidPairBounds at h
    rw [roundSolidPairWeight_quarter,quarterRoundSolidHomeomorph_dist] at h
    constructor <;> nlinarith only [h.1,h.2]

 theorem roundSolidLimit_cap_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),
      ((p : UnitSpace) 2=0 ∨ (p : UnitSpace) 2=1) → RoundSolidPairBounds K k q p := by
  obtain ⟨K,hK,h⟩ := roundSolidLimit_cap_boundary_bilateral
  refine ⟨K,hK,?_⟩
  intro k q p hp
  rcases hp with hp | hp
  · have he := (roundSolidBottom_eq_self_iff p).2 hp
    have hh := (h k q p).1
    simpa only [RoundSolidPairBounds,roundSolidPairWeight,he] using hh
  · have he := (roundSolidTop_eq_self_iff p).2 hp
    have hh := (h k q p).2
    simpa only [RoundSolidPairBounds,roundSolidPairWeight,he] using hh

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidPairWeight
#print axioms RicciVerification.Grushin.Wu.RoundSolidPairBounds
#print axioms RicciVerification.Grushin.Wu.roundSolidPairWeight_nonneg
#print axioms RicciVerification.Grushin.Wu.quarterRoundSolidHomeomorph_dist
#print axioms RicciVerification.Grushin.Wu.roundSolidPairWeight_quarter
#print axioms RicciVerification.Grushin.Wu.roundSolidPairWeight_sourceChild
#print axioms RicciVerification.Grushin.Wu.roundSolidPairBounds_sourceChild
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_pair_bounds
