module

public import RicciVerification.GrushinRoundPairTerminalCases

/-! ALL true Euclidean source/target pairs in the full closed solid.
A finite-depth induction uses source distance expansion49 and exact
homogeneous child transport, retaining bent input quarter turns. Positive
distance cannot remain in a common child indefinitely. The identical-point
case is explicit. One actual constant precedes BOTH prototypes and ALL
pairs; no finite-shell or boundary premise remains in the final theorem. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local instance] Classical.propDecidable

 theorem roundSolidPairBounds_at_depth (K : ℝ)
    (hLeaf : ∀(k : Bool)(q p : roundSolidCylinder),(1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖ →
      RoundSolidPairBounds K k q p)
    (hDistinct : ∀(k : Bool)(i j : Fin 49)(q p : roundSolidCylinder),i≠j →
      RoundSolidPairBounds K k (roundSolidSourceChild i q) (roundSolidSourceChild j p))
    (n : ℕ) : ∀(k : Bool)(q p : roundSolidCylinder),
      (1/49 : ℝ)^n≤dist (q : UnitSpace) (p : UnitSpace) → RoundSolidPairBounds K k q p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k q p he
    by_cases hq : (1/49 : ℝ)≤‖crossCoordinates (q : UnitSpace)‖
    · exact hLeaf k q p hq
    by_cases hp : (1/49 : ℝ)≤‖crossCoordinates (p : UnitSpace)‖
    · exact roundSolidPairBounds_symm (hLeaf k p q hp)
    have hqIn := (lt_of_not_ge hq).le
    have hpIn := (lt_of_not_ge hp).le
    let i := roundHeightCell (roundSolidLevel q)
    let j := roundHeightCell (roundSolidLevel p)
    let q' := roundSolidChildPreimage q hqIn
    let p' := roundSolidChildPreimage p hpIn
    have hqe : roundSolidSourceChild i q'=q := roundSolidSourceChild_preimage q hqIn
    have hpe : roundSolidSourceChild j p'=p := roundSolidSourceChild_preimage p hpIn
    by_cases hij : i=j
    · have hpe' : roundSolidSourceChild i p'=p := by rw [hij];exact hpe
      have hd := roundSourceChildMap_dist i (q' : UnitSpace) (p' : UnitSpace)
      change dist (roundSolidSourceChild i q' : UnitSpace) (roundSolidSourceChild i p' : UnitSpace)=
        (1/49 : ℝ)*dist (q' : UnitSpace) (p' : UnitSpace) at hd
      rw [hqe,hpe'] at hd
      cases n with
      | zero =>
        have he1 : (1 : ℝ)≤dist (q : UnitSpace) (p : UnitSpace) := by simpa only [pow_zero] using he
        have hloc := roundSolidCylinder_dist_le_three q' p'
        exfalso
        nlinarith only [he1,hd,hloc]
      | succ n =>
        have hnext : (1/49 : ℝ)^n≤dist (q' : UnitSpace) (p' : UnitSpace) := by
          rw [pow_succ] at he
          nlinarith only [he,hd]
        have H : RoundSolidPairBounds K k (roundSolidSourceChild i q') (roundSolidSourceChild i p') := by
          apply roundSolidPairBounds_sourceChild K k i q' p'
          by_cases hs : roundPrototypeStraight k i
          · simp only [hs,ite_true]
            exact ih n (Nat.lt_succ_self n) false q' p' hnext
          · simp only [hs,ite_false]
            apply ih n (Nat.lt_succ_self n) true
            rwa [quarterRoundSolidHomeomorph_dist]
        simpa only [hqe,hpe'] using H
    · have H := hDistinct k i j q' p' hij
      simpa only [hqe,hpe] using H

 theorem roundSolidLimit_all_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(q p : roundSolidCylinder),RoundSolidPairBounds K k q p := by
  obtain ⟨K,hK,hLeaf,hDistinct⟩ := roundSolidLimit_pair_terminal_cases
  refine ⟨K,hK,?_⟩
  intro k q p
  by_cases he : dist (q : UnitSpace) (p : UnitSpace)=0
  · have hqp : q=p := Subtype.ext (dist_eq_zero.mp he)
    subst p
    simp only [RoundSolidPairBounds,dist_self,zero_pow (by decide : 2≠0),mul_zero,le_refl,and_self]
  · have hePos : 0<dist (q : UnitSpace) (p : UnitSpace) := lt_of_le_of_ne dist_nonneg (Ne.symm he)
    have ht : Tendsto (fun n : ℕ => (1/49 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev : ∀ᶠ n : ℕ in atTop,(1/49 : ℝ)^n<dist (q : UnitSpace) (p : UnitSpace) :=
      (tendsto_order.mp ht).2 _ hePos
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
    exact roundSolidPairBounds_at_depth K hLeaf hDistinct N k q p (hN N le_rfl).le

 theorem roundSolidLimit_injective (k : Bool) : Function.Injective (roundSolidLimit k) := by
  obtain ⟨K,_hK,h⟩ := roundSolidLimit_all_pair_bounds
  intro q p he
  have hl := (h k q p).1
  rw [he,dist_self] at hl
  have hd : dist (q : UnitSpace) (p : UnitSpace)=0 := by
    nlinarith only [hl,dist_nonneg (x:=(q : UnitSpace)) (y:=(p : UnitSpace))]
  exact Subtype.ext (dist_eq_zero.mp hd)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidPairBounds_at_depth
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_all_pair_bounds
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_injective
