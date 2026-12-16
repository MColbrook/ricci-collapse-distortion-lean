module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! One actual nonzero C∞ compact bump for the constructive L1 endpoint.
Mathlib's finite-dimensional ContDiffBump construction (Apache-2.0) is
reused with explicit centre and radii. Its derivative constants are fixed
absolute real constants, obtained from the compact support of the actual
derivatives; there is no special-graph or wavepacket assumption. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open Set Metric
open scoped ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

def baseBump : ContDiffBump ((1/2,1/2) : ℝ × ℝ) where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def baseBumpFunction (q : ℝ × ℝ) : ℝ := baseBump q

lemma baseBumpFunction_contDiff : ContDiff ℝ ∞ baseBumpFunction := baseBump.contDiff
lemma baseBumpFunction_hasCompactSupport : HasCompactSupport baseBumpFunction :=
  baseBump.hasCompactSupport

lemma baseBumpFunction_mem (q : ℝ × ℝ) : baseBumpFunction q ∈ Icc (0 : ℝ) 1 :=
  ⟨baseBump.nonneg,baseBump.le_one⟩

@[simp] lemma baseBumpFunction_centre : baseBumpFunction (1/2,1/2) = 1 := by
  apply baseBump.one_of_mem_closedBall
  simp only [mem_closedBall,dist_self]
  norm_num [baseBump]

lemma baseBumpFunction_support : Function.support baseBumpFunction ⊆
    Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro q hq
  change q ∈ Function.support (fun q : ℝ × ℝ => baseBump q) at hq
  rw [baseBump.support_eq] at hq
  have hh : |q.1-1/2| < 1/4 ∧ |q.2-1/2| < 1/4 := by
    simpa only [mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff,baseBump] using hq
  rcases abs_lt.mp hh.1 with ⟨h1,h2⟩
  rcases abs_lt.mp hh.2 with ⟨h3,h4⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

def bumpDirection (i : Fin 2) : ℝ × ℝ := if i = 0 then (1,0) else (0,1)

def baseBumpPartial (i : Fin 2) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ baseBumpFunction q (bumpDirection i)

def baseBumpSecondPartial (i j : Fin 2) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ (baseBumpPartial i) q (bumpDirection j)

lemma baseBumpPartial_contDiff (i : Fin 2) : ContDiff ℝ ∞ (baseBumpPartial i) := by
  have hh := baseBumpFunction_contDiff.contDiff_fderiv_apply (m := (∞ : ℕ∞ω)) (by simp)
  exact hh.comp (contDiff_id.prodMk contDiff_const)

lemma baseBumpPartial_hasCompactSupport (i : Fin 2) : HasCompactSupport (baseBumpPartial i) :=
  baseBumpFunction_hasCompactSupport.fderiv_apply (𝕜 := ℝ) (bumpDirection i)

lemma baseBumpSecondPartial_contDiff (i j : Fin 2) : ContDiff ℝ ∞ (baseBumpSecondPartial i j) := by
  have hh := (baseBumpPartial_contDiff i).contDiff_fderiv_apply (m := (∞ : ℕ∞ω)) (by simp)
  exact hh.comp (contDiff_id.prodMk contDiff_const)

lemma baseBumpSecondPartial_hasCompactSupport (i j : Fin 2) :
    HasCompactSupport (baseBumpSecondPartial i j) :=
  (baseBumpPartial_hasCompactSupport i).fderiv_apply (𝕜 := ℝ) (bumpDirection j)

/-- All six actual first and second coordinate partials of the fixed
concrete bump have one absolute bound independent of later scales. -/
theorem baseBumpFunction_derivative_bounds : ∃ C : ℝ, 0 < C ∧
    (∀ (i : Fin 2) (q : ℝ × ℝ), |baseBumpPartial i q| ≤ C) ∧
    (∀ (i j : Fin 2) (q : ℝ × ℝ), |baseBumpSecondPartial i j q| ≤ C) := by
  have hfirst (i : Fin 2) : ∃ C : ℝ, ∀ q, |baseBumpPartial i q| ≤ C := by
    simpa only [Real.norm_eq_abs] using
      (baseBumpPartial_contDiff i).continuous.bounded_above_of_compact_support
        (baseBumpPartial_hasCompactSupport i)
  have hsecond (i j : Fin 2) : ∃ C : ℝ, ∀ q, |baseBumpSecondPartial i j q| ≤ C := by
    simpa only [Real.norm_eq_abs] using
      (baseBumpSecondPartial_contDiff i j).continuous.bounded_above_of_compact_support
        (baseBumpSecondPartial_hasCompactSupport i j)
  choose C1 hC1 using hfirst
  choose C2 hC2 using hsecond
  let C := 1+|C1 0|+|C1 1|+|C2 0 0|+|C2 0 1|+|C2 1 0|+|C2 1 1|
  refine ⟨C,by dsimp [C];positivity,?_,?_⟩
  · intro i q
    have hi := hC1 i q
    fin_cases i <;> dsimp [C] at * <;> linarith [le_abs_self (C1 0),le_abs_self (C1 1),
      abs_nonneg (C1 0),abs_nonneg (C1 1),abs_nonneg (C2 0 0),abs_nonneg (C2 0 1),
      abs_nonneg (C2 1 0),abs_nonneg (C2 1 1)]
  · intro i j q
    have hij := hC2 i j q
    fin_cases i <;> fin_cases j <;> dsimp [C] at * <;> linarith [
      le_abs_self (C2 0 0),le_abs_self (C2 0 1),le_abs_self (C2 1 0),le_abs_self (C2 1 1),
      abs_nonneg (C1 0),abs_nonneg (C1 1),abs_nonneg (C2 0 0),abs_nonneg (C2 0 1),
      abs_nonneg (C2 1 0),abs_nonneg (C2 1 1)]

#print axioms baseBumpFunction_contDiff
#print axioms baseBumpFunction_centre
#print axioms baseBumpFunction_support
#print axioms baseBumpFunction_derivative_bounds

end
end RicciVerification.L1Endpoint
