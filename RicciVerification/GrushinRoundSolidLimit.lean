module

public import RicciVerification.GrushinRoundSolidIterations

/-! A genuine limit of the ACTUAL coupled I/L finite iterations on the
whole solid cylinder. Completeness and explicit uniform geometric tails
pay existence and range in the literal parents. This does NOT yet assert
continuity, cap coherence, injectivity, surjectivity or Grushin metric
bounds for the limit. Those are independent remaining obligations. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidLimit (k : Bool) (q : roundSolidCylinder) : UnitSpace :=
    Classical.choose (cauchySeq_tendsto_of_complete (roundSolidApprox_cauchy k q))

 theorem roundSolidLimit_tendsto (k : Bool) (q : roundSolidCylinder) :
    Tendsto (fun n : ℕ => roundSolidApprox n k q) atTop (𝓝 (roundSolidLimit k q)) :=
    Classical.choose_spec (cauchySeq_tendsto_of_complete (roundSolidApprox_cauchy k q))

 theorem roundSolidLimit_mem (k : Bool) (q : roundSolidCylinder) :
    roundSolidLimit k q∈roundPrototypeParent k :=
    (roundPrototypeParent_closed k).mem_of_tendsto (roundSolidLimit_tendsto k q)
      (Filter.Eventually.of_forall (fun n => roundSolidApprox_mem n k q))

 theorem roundSolidLimit_norm (k : Bool) (q : roundSolidCylinder) : ‖roundSolidLimit k q‖≤14 :=
    roundPrototypeParent_norm (roundSolidLimit_mem k q)

 theorem roundSolidLimit_uniform_tail (n : ℕ) (k : Bool) (q : roundSolidCylinder) :
    dist (roundSolidApprox n k q) (roundSolidLimit k q)≤(49/3 : ℝ)*(1/7 : ℝ)^n := by
  have h := dist_le_of_le_geometric_of_tendsto (1/7 : ℝ) 14 (by norm_num)
    (fun j => roundSolidApprox_increment j k q) (roundSolidLimit_tendsto k q) n
  convert h using 1 <;> ring

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_tendsto
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_mem
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_norm
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_uniform_tail
