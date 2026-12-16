/-
Reuse: the Tau Ceti contributors' scalar-Lp Clarkson theorem
MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le, from
TauCeti/MeasureTheory/Function/Lp/UniformConvex.lean, exact pinned revision
c7c4564a2d2b8569c6b0b754ab2de02515355909, Apache-2.0.
The real-power tangent estimate is Mathlib's checked Bernoulli inequality.
-/
module

public import RicciVerification.BanachSubmissionStatement
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Exact original-norm power modulus and sharp lower specialization for
scalar Ls when s>=2. The sharp quadratic modulus when 1<s<2 is separate;
we do not substitute the weaker conjugate exponent in that range. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped ENNReal ContDiff Manifold
open MeasureTheory
namespace RicciVerification.BanachVertical
noncomputable section

def clarksonPowerConstant (q : ℝ) : ℝ := 1/(q*(2 : ℝ)^q)

lemma clarksonPowerConstant_pos {q : ℝ} (hq : 0 < q) :
    0 < clarksonPowerConstant q := by unfold clarksonPowerConstant; positivity

/-- A genuine quantitative source sphere modulus in the unchanged norm,
proved from the exact Clarkson inequality rather than assuming convexity. -/
theorem hasPowerConvexity_of_clarkson {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} (hq : 2 ≤ q)
    (hC : ∀ u v : E, ‖u+v‖^q+‖u-v‖^q ≤
      (2 : ℝ)^(q-1)*(‖u‖^q+‖v‖^q)) :
    HasPowerConvexity E q (clarksonPowerConstant q) := by
  intro u v hu hv
  let M := ‖u+v‖/2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hq0 : 0 < q := by linarith
  have h2q : 0 < (2 : ℝ)^q := by positivity
  have hcoef : (2 : ℝ)^(q-1)*(1+1) = (2 : ℝ)^q := by
    calc
      _ = (2 : ℝ)^(q-1)*(2 : ℝ)^(1 : ℝ) := by norm_num
      _ = (2 : ℝ)^(q-1+1) := (Real.rpow_add (by norm_num) _ _).symm
      _ = _ := by congr 1; ring
  have hb := hC u v
  rw [hu,hv,Real.one_rpow,hcoef] at hb
  have hm : ‖u+v‖ = 2*M := by dsimp [M]; ring
  have hmp : ‖u+v‖^q = (2 : ℝ)^q*M^q := by
    rw [hm,Real.mul_rpow (by norm_num) hM]
  rw [hmp] at hb
  have ht := one_add_mul_self_le_rpow_one_add
    (s := M-1) (p := q) (by linarith) (by linarith)
  rw [show 1+(M-1)=M by ring] at ht
  have ht' := mul_le_mul_of_nonneg_left ht h2q.le
  change (1/(q*(2 : ℝ)^q))*‖u-v‖^q ≤ 1-M
  rw [one_div,mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ (mul_pos hq0 h2q)).mpr
  nlinarith

/-- Arbitrary underlying measure spaces, real or complex scalar Ls, and
no finite-dimensional restriction. This retains the exact exponent q=s. -/
theorem scalarLp_hasPowerConvexity {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 2 ≤ s) (hsTop : s ≠ (∞ : ℝ≥0∞)) :
    HasPowerConvexity (Lp 𝕜 s μ) s.toReal (clarksonPowerConstant s.toReal) := by
  have hq : 2 ≤ s.toReal := by
    simpa using ENNReal.toReal_mono hsTop hs
  exact hasPowerConvexity_of_clarkson hq
    (fun u v => MeasureTheory.Lp.norm_add_rpow_add_norm_sub_rpow_le hs hsTop u v)

#print axioms hasPowerConvexity_of_clarkson
#print axioms scalarLp_hasPowerConvexity

end
end RicciVerification.BanachVertical
