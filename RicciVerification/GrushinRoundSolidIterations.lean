module

public import RicciVerification.GrushinRoundSolidRefine
public import Mathlib.Analysis.SpecificLimits.Basic

/-! ACTUAL finite iterations of the coupled I/L refinement, starting at
zero in both literal parents. Parent containment and the proved1/7 output
contraction give a uniform geometric increment bound. No continuity of
the finite iterates, filled-cap coherence or global embedding is assumed. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidApprox : ℕ → RoundSolidFamily
  | 0 => fun _ _ => 0
  | n+1 => roundSolidRefine (roundSolidApprox n)

 theorem roundSolidApprox_zero (k : Bool) (q : roundSolidCylinder) : roundSolidApprox 0 k q=0 := rfl

 theorem roundSolidApprox_succ (n : ℕ) (k : Bool) (q : roundSolidCylinder) :
    roundSolidApprox (n+1) k q=roundSolidRefine (roundSolidApprox n) k q := rfl

 theorem roundSolidApprox_mem (n : ℕ) : RoundSolidFamilyInParents (roundSolidApprox n) := by
  induction n with
  | zero =>
      intro k q
      exact roundPrototypeParent_zero k
  | succ n ih => exact roundSolidRefine_mem ih

 theorem roundSolidApprox_initial_increment (k : Bool) (q : roundSolidCylinder) :
    dist (roundSolidApprox 0 k q) (roundSolidApprox 1 k q)≤14 := by
  rw [roundSolidApprox_zero,dist_zero_left]
  exact roundPrototypeParent_norm (roundSolidApprox_mem 1 k q)

 theorem roundSolidApprox_increment (n : ℕ) (k : Bool) (q : roundSolidCylinder) :
    dist (roundSolidApprox n k q) (roundSolidApprox (n+1) k q)≤14*(1/7 : ℝ)^n := by
  induction n generalizing k q with
  | zero => simpa only [pow_zero,mul_one] using roundSolidApprox_initial_increment k q
  | succ n ih =>
      rw [roundSolidApprox_succ,roundSolidApprox_succ (n+1)]
      have h := roundSolidRefine_uniform_contraction (by positivity : 0≤14*(1/7 : ℝ)^n) ih k q
      convert h using 1 <;> rw [pow_succ] <;> ring

 theorem roundSolidApprox_cauchy (k : Bool) (q : roundSolidCylinder) :
    CauchySeq (fun n : ℕ => roundSolidApprox n k q) :=
    cauchySeq_of_le_geometric (1/7) 14 (by norm_num) (fun n => roundSolidApprox_increment n k q)

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidApprox
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_zero
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_succ
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_mem
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_initial_increment
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_increment
#print axioms RicciVerification.Grushin.Wu.roundSolidApprox_cauchy
