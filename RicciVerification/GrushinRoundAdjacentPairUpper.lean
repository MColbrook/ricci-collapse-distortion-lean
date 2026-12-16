module

public import RicciVerification.GrushinRoundPairChainUpper
public import RicciVerification.GrushinRoundAdjacentSourceGeometry

/-! Actual target upper control between ANY points of adjacent closed
children. Three cap-controlled legs share the literal filled source face.
One constant precedes both prototypes, all48 adjacencies and all inputs.
This is an upper estimate; the inverse direction remains separate. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_adjacent_pair_upper :
    ∃U : ℝ,1≤U ∧ ∀(k : Bool)(i : Fin 48)(q p : roundSolidCylinder),
      roundSolidPairWeight (roundSolidSourceChild i.castSucc q) (roundSolidSourceChild i.succ p)*
          (dist (roundSolidLimit k (roundSolidSourceChild i.castSucc q))
            (roundSolidLimit k (roundSolidSourceChild i.succ p)))^2≤
        U*(dist (roundSolidSourceChild i.castSucc q : UnitSpace) (roundSolidSourceChild i.succ p : UnitSpace))^2 := by
  obtain ⟨K,hK,h⟩ := roundSolidLimit_child_cap_pair_bounds
  refine ⟨54*K,by linarith only [hK],?_⟩
  intro k i q p
  have h₁ := h k i.castSucc q (roundSolidTop q) (Or.inr (show (roundSolidTop q : UnitSpace) 2=1 from rfl))
  have h₂ := h k i.castSucc (roundSolidTop q) (roundSolidTop p)
    (Or.inr (show (roundSolidTop p : UnitSpace) 2=1 from rfl))
  have h₃ : RoundSolidPairBounds K k (roundSolidSourceChild i.castSucc (roundSolidTop p))
      (roundSolidSourceChild i.succ p) := by
    simpa only [roundSolidSourceChild_adjacent_cap] using roundSolidPairBounds_symm
      (h k i.succ p (roundSolidBottom p) (Or.inl (show (roundSolidBottom p : UnitSpace) 2=0 from rfl)))
  have hd := roundSolidSourceChild_adjacent_legs i q p
  exact roundSolidLimit_chain_three_upper K (by linarith only [hK]) k
    (roundSolidSourceChild i.castSucc q) (roundSolidSourceChild i.castSucc (roundSolidTop q))
    (roundSolidSourceChild i.castSucc (roundSolidTop p)) (roundSolidSourceChild i.succ p)
    h₁ h₂ h₃ hd.1 hd.2.1 hd.2.2

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_adjacent_pair_upper
