module

public import RicciVerification.GrushinRoundExitEscape

/-! One absolute constant pays BOTH endpoint escape estimates on the
whole actual solid, for both prototypes. The exact zero preimages of the
actual entry and exit normals are precisely the two original source caps.
This does not assert global pairwise injectivity or an embedding. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_endpoint_escape :
    ∃C : NNReal,2≤C ∧ ∀(k : Bool)(q : roundSolidCylinder),
      (((q : UnitSpace) 2)^2≤196*(C : ℝ)^2*(‖crossCoordinates (q : UnitSpace)‖+(q : UnitSpace) 2)*(roundSolidLimit k q 2)^2) ∧
      ((1-(q : UnitSpace) 2)^2≤196*(C : ℝ)^2*(‖crossCoordinates (q : UnitSpace)‖+(1-(q : UnitSpace) 2))*
        (curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))^2) := by
  obtain ⟨A,hA,hentry⟩ := roundSolidLimit_entry_escape
  obtain ⟨B,_hB,hexit⟩ := roundSolidLimit_exit_escape
  let C : NNReal := max A B
  have hAC : (A : ℝ)≤(C : ℝ) := by exact_mod_cast (le_max_left A B)
  have hBC : (B : ℝ)≤(C : ℝ) := by exact_mod_cast (le_max_right A B)
  have hA2 := pow_le_pow_left₀ A.coe_nonneg hAC 2
  have hB2 := pow_le_pow_left₀ B.coe_nonneg hBC 2
  refine ⟨C,hA.trans (le_max_left A B),?_⟩
  intro k q
  constructor
  · have hw := add_nonneg (norm_nonneg (crossCoordinates (q : UnitSpace))) q.property.2.1
    have hm := mul_le_mul_of_nonneg_right hA2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤196) hw) (sq_nonneg (roundSolidLimit k q 2)))
    nlinarith only [hentry k q,hm]
  · have hw := add_nonneg (norm_nonneg (crossCoordinates (q : UnitSpace))) (sub_nonneg.mpr q.property.2.2)
    have hm := mul_le_mul_of_nonneg_right hB2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ)≤196) hw)
        (sq_nonneg (curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q))))
    nlinarith only [hexit k q,hm]

 theorem roundSolidLimit_entry_zero_iff (k : Bool) (q : roundSolidCylinder) :
    roundSolidLimit k q 2=0 ↔ (q : UnitSpace) 2=0 := by
  constructor
  · intro he
    by_contra ht
    have htp : 0<(q : UnitSpace) 2 := lt_of_le_of_ne q.property.2.1 (Ne.symm ht)
    have hp := roundSolidLimit_entry_positive k q htp
    rw [he] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  · intro ht
    have hq := roundSolidCylinder_eq_cap q false ht
    rw [hq]
    exact roundSolidLimit_cap_zero_height k _ _

 theorem roundSolidLimit_exit_zero_iff (k : Bool) (q : roundSolidCylinder) :
    curveExit (roundPrototypeCurveKind k) (roundSolidLimit k q)=0 ↔ (q : UnitSpace) 2=1 := by
  constructor
  · intro he
    by_contra ht
    have htp : 0<1-(q : UnitSpace) 2 := sub_pos.mpr (lt_of_le_of_ne q.property.2.2 ht)
    have hp := roundSolidLimit_exit_positive k q htp
    rw [he] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  · intro ht
    have hq := roundSolidCylinder_eq_cap q true ht
    rw [hq]
    cases k
    · rw [roundSolidLimit_I_cap_one]
      norm_num [roundPrototypeCurveKind,curveExit,joinCrossHeight]
    · rw [roundSolidLimit_L_cap_one]
      norm_num [roundPrototypeCurveKind,curveExit,lBlockReflection,joinCrossHeight]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_endpoint_escape
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_entry_zero_iff
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_exit_zero_iff
