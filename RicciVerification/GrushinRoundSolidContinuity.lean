module

public import RicciVerification.GrushinRoundRefineContinuity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! GLOBAL continuity of the ACTUAL coupled solid limit, including its
axis and all seams. Coherent continuous approximations start at the actual
proved seed. Uniform error28*7^-n to the existing fixed limit pays uniform
convergence and canonical uniform-limit continuity. No metric lower bound,
injectivity, surjectivity or infinite Grushin embedding is asserted. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidContinuousApprox : ℕ → RoundSolidFamily
  | 0 => roundSolidSeed
  | n+1 => roundSolidRefine (roundSolidContinuousApprox n)

 def roundSolidContinuousProfile : ℕ → RoundSolidProfile
  | 0 => fun x _ => roundCapSeedProfile x
  | n+1 => roundSolidRefinedProfile (roundSolidContinuousProfile n)

 theorem roundSolidContinuousApprox_coherent (n : ℕ) :
    RoundSolidCoherent (roundSolidContinuousApprox n) (roundSolidContinuousProfile n) := by
  induction n with
  | zero => exact roundSolidSeed_coherent
  | succ n ih => exact roundSolidRefine_coherent ih

 theorem roundSolidContinuousApprox_parents (n : ℕ) : RoundSolidFamilyInParents (roundSolidContinuousApprox n) :=
    (roundSolidContinuousApprox_coherent n).parents

 theorem continuous_roundSolidContinuousApprox (n : ℕ) (k : Bool) : Continuous (roundSolidContinuousApprox n k) := by
  induction n generalizing k with
  | zero => exact continuous_roundSolidSeed k
  | succ n ih => exact continuous_roundSolidRefine (roundSolidContinuousApprox_coherent n) ih k

 theorem roundSolidContinuousApprox_uniform_error (n : ℕ) (k : Bool) (q : roundSolidCylinder) :
    dist (roundSolidContinuousApprox n k q) (roundSolidLimit k q)≤28*(1/7 : ℝ)^n := by
  induction n generalizing k q with
  | zero =>
      change dist (roundSolidSeed k q) (roundSolidLimit k q)≤28*(1/7 : ℝ)^0
      norm_num only [pow_zero,mul_one]
      have hs := roundPrototypeParent_norm (roundSolidSeed_parents k q)
      have hl := roundSolidLimit_norm k q
      have ht := dist_triangle (roundSolidSeed k q) 0 (roundSolidLimit k q)
      rw [dist_zero_right,dist_zero_left] at ht
      linarith only [hs,hl,ht]
  | succ n ih =>
      change dist (roundSolidRefine (roundSolidContinuousApprox n) k q) (roundSolidLimit k q)≤28*(1/7 : ℝ)^(n+1)
      rw [roundSolidLimit_fixed k q]
      have h := roundSolidRefine_uniform_contraction (by positivity : 0≤28*(1/7 : ℝ)^n) ih k q
      convert h using 1 <;> rw [pow_succ] <;> ring

 theorem roundSolidContinuousApprox_tendstoUniformly (k : Bool) :
    TendstoUniformly (fun n : ℕ => roundSolidContinuousApprox n k) (roundSolidLimit k) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hp : Tendsto (fun n : ℕ => (1/7 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hg : Tendsto (fun n : ℕ => (28 : ℝ)*(1/7 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hp
  have he : ∀ᶠ n : ℕ in atTop,(28 : ℝ)*(1/7 : ℝ)^n<ε := (tendsto_order.mp hg).2 ε hε
  exact he.mono (fun n hn q => by
    rw [dist_comm]
    exact lt_of_le_of_lt (roundSolidContinuousApprox_uniform_error n k q) hn)

 theorem continuous_roundSolidLimit (k : Bool) : Continuous (roundSolidLimit k) := by
  exact (roundSolidContinuousApprox_tendstoUniformly k).continuous
    (Filter.Eventually.of_forall (fun n => continuous_roundSolidContinuousApprox n k)).frequently

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidContinuousApprox
#print axioms RicciVerification.Grushin.Wu.roundSolidContinuousProfile
#print axioms RicciVerification.Grushin.Wu.roundSolidContinuousApprox_coherent
#print axioms RicciVerification.Grushin.Wu.roundSolidContinuousApprox_parents
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidContinuousApprox
#print axioms RicciVerification.Grushin.Wu.roundSolidContinuousApprox_uniform_error
#print axioms RicciVerification.Grushin.Wu.roundSolidContinuousApprox_tendstoUniformly
#print axioms RicciVerification.Grushin.Wu.continuous_roundSolidLimit
