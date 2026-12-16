module

public import RicciVerification.GrushinRoundAdjacentPairLower
public import RicciVerification.GrushinRoundAdjacentPairUpper
public import RicciVerification.GrushinRoundNonadjacentPairBounds

/-! A single actual constant controls EVERY pair of distinct closed
children for BOTH prototypes. Adjacent children use filled-face proofs;
nonadjacent children use their genuine source and target separation.
The same-child and finite-shell cases remain separate obligations. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_adjacent_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(i : Fin 48)(q p : roundSolidCylinder),
      RoundSolidPairBounds K k (roundSolidSourceChild i.castSucc q) (roundSolidSourceChild i.succ p) := by
  obtain ⟨A,hA,hl⟩ := roundSolidLimit_adjacent_pair_lower
  obtain ⟨U,_hU,hu⟩ := roundSolidLimit_adjacent_pair_upper
  let K := max A U
  have hAK : A≤K := le_max_left _ _
  have hUK : U≤K := le_max_right _ _
  refine ⟨K,hA.trans hAK,?_⟩
  intro k i q p
  constructor
  · have hm := mul_le_mul_of_nonneg_right hAK
      (mul_nonneg (roundSolidPairWeight_nonneg (roundSolidSourceChild i.castSucc q) (roundSolidSourceChild i.succ p))
        (sq_nonneg (dist (roundSolidLimit k (roundSolidSourceChild i.castSucc q))
          (roundSolidLimit k (roundSolidSourceChild i.succ p)))))
    change _≤_
    nlinarith only [hl k i q p,hm]
  · exact (hu k i q p).trans (mul_le_mul_of_nonneg_right hUK
      (sq_nonneg (dist (roundSolidSourceChild i.castSucc q : UnitSpace) (roundSolidSourceChild i.succ p : UnitSpace))))

 theorem roundSolidLimit_distinct_child_pair_bounds :
    ∃K : ℝ,1≤K ∧ ∀(k : Bool)(i j : Fin 49)(q p : roundSolidCylinder),i≠j →
      RoundSolidPairBounds K k (roundSolidSourceChild i q) (roundSolidSourceChild j p) := by
  obtain ⟨A,hA,hAdjacent⟩ := roundSolidLimit_adjacent_pair_bounds
  let K := max A 20000000
  have hAK : A≤K := le_max_left _ _
  have hNK : (20000000 : ℝ)≤K := le_max_right _ _
  refine ⟨K,hA.trans hAK,?_⟩
  intro k
  have hOrdered (i j : Fin 49) (hij : i.val<j.val) (q p : roundSolidCylinder) :
      RoundSolidPairBounds K k (roundSolidSourceChild i q) (roundSolidSourceChild j p) := by
    by_cases hnext : i.val+1=j.val
    · let z : Fin 48 := ⟨i.val,by have hj:=j.isLt;omega⟩
      have hi : i=z.castSucc := by apply Fin.ext;rfl
      have hj : j=z.succ := by apply Fin.ext;exact hnext.symm
      rw [hi,hj]
      exact roundSolidPairBounds_mono hAK (hAdjacent k z q p)
    · exact roundSolidPairBounds_mono hNK (roundSolidLimit_nonadjacent_pair_bounds k i j (by omega) q p)
  intro i j q p hne
  by_cases hij : i.val<j.val
  · exact hOrdered i j hij q p
  · have hv : i.val≠j.val := fun he => hne (Fin.ext he)
    exact roundSolidPairBounds_symm (hOrdered j i (by omega) p q)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_adjacent_pair_bounds
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_distinct_child_pair_bounds
