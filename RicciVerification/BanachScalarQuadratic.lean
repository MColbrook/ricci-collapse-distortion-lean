module

public import RicciVerification.UniformConvexityPower
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Genuine scalar quadratic midpoint gain for 1<s<=2. The actual
power function minus its explicit quadratic correction is convex and
increasing on [0,1], proved by derivatives. Applying it to norms and the
parallelogram identity covers both real and complex scalar values. This
is the scalar input towards the sharp original-norm Ls modulus. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set
namespace RicciVerification.BanachVertical
noncomputable section

def scalarPowerCorrection (s x : ℝ) : ℝ := x^s - (s*(s-1)/2)*x^2

def scalarPowerCorrectionDeriv (s x : ℝ) : ℝ := s*x^(s-1)-s*(s-1)*x

lemma scalarPowerCorrection_hasDeriv {s : ℝ} (hs : 1 < s) (x : ℝ) :
    HasDerivAt (scalarPowerCorrection s) (scalarPowerCorrectionDeriv s x) x := by
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := s) (Or.inr hs.le)
  have hsq := ((hasDerivAt_id x).pow 2).const_mul (s*(s-1)/2)
  convert hp.sub hsq using 1 <;> (try funext y) <;>
    dsimp [scalarPowerCorrection, scalarPowerCorrectionDeriv] <;> ring

lemma scalarPowerCorrectionDeriv_hasDeriv {s x : ℝ} (hx : 0 < x) :
    HasDerivAt (scalarPowerCorrectionDeriv s)
      (s*(s-1)*x^(s-2)-s*(s-1)) x := by
  have hp := (Real.hasDerivAt_rpow_const (x := x) (p := s-1) (Or.inl hx.ne')).const_mul s
  have hi := (hasDerivAt_id x).const_mul (s*(s-1))
  have hexp : s-1-1 = s-2 := by ring
  convert hp.sub hi using 1 <;> (try funext y) <;>
    (try dsimp [scalarPowerCorrectionDeriv]) <;> (try rw [hexp]) <;> ring

lemma scalarPowerCorrection_deriv {s : ℝ} (hs : 1 < s) :
    deriv (scalarPowerCorrection s) = scalarPowerCorrectionDeriv s :=
  funext fun x => (scalarPowerCorrection_hasDeriv hs x).deriv

/-- Convexity of the actual corrected scalar power, including zero and
both endpoints. The second derivative is only needed in the interior. -/
theorem scalarPowerCorrection_convex {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (scalarPowerCorrection s) := by
  have hcont : Continuous (scalarPowerCorrection s) :=
    continuous_iff_continuousAt.mpr fun x => (scalarPowerCorrection_hasDeriv hs x).continuousAt
  have hd : Differentiable ℝ (scalarPowerCorrection s) :=
    fun x => (scalarPowerCorrection_hasDeriv hs x).differentiableAt
  have hinter : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 1) hcont.continuousOn hd.differentiableOn
  · intro x hx
    rw [hinter] at hx
    rw [scalarPowerCorrection_deriv hs]
    exact (scalarPowerCorrectionDeriv_hasDeriv hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [hinter] at hx
    change 0 ≤ deriv (deriv (scalarPowerCorrection s)) x
    rw [scalarPowerCorrection_deriv hs,(scalarPowerCorrectionDeriv_hasDeriv hx.1).deriv]
    have hp : 1 ≤ x^(s-2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2.le
      (by linarith)
    have hc : 0 ≤ s*(s-1) := by positivity
    nlinarith

/-- Monotonicity needed to pass the scalar corrected power through the
triangle inequality; no convexity estimate is assumed. -/
theorem scalarPowerCorrection_monotone {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    MonotoneOn (scalarPowerCorrection s) (Icc (0 : ℝ) 1) := by
  have hcont : Continuous (scalarPowerCorrection s) :=
    continuous_iff_continuousAt.mpr fun x => (scalarPowerCorrection_hasDeriv hs x).continuousAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont.continuousOn
  · intro x hx
    exact (scalarPowerCorrection_hasDeriv hs x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [scalarPowerCorrection_deriv hs]
    have hp : x ≤ x^(s-1) := Real.self_le_rpow_of_le_one hx.1.le hx.2.le (by linarith)
    unfold scalarPowerCorrectionDeriv
    have hs0 : 0 < s := by linarith
    have hpx := mul_le_mul_of_nonneg_left hp hs0.le
    have hcoef := mul_le_mul_of_nonneg_right (show s-1 ≤ 1 by linarith)
      (mul_nonneg hs0.le hx.1.le)
    nlinarith

/-- Exact quadratic midpoint gain on the scalar unit ball, valid for real
or complex scalar values (and every real inner product space). -/
theorem scalar_unit_quadratic_gain {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2)
    (u v : V) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    (s*(s-1)/8)*‖u-v‖^2 ≤ (‖u‖^s+‖v‖^s)/2 - (‖u+v‖/2)^s := by
  have hc := scalarPowerCorrection_convex hs hs2
  have hm := scalarPowerCorrection_monotone hs hs2
  have hu' : ‖u‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _,hu⟩
  have hv' : ‖v‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _,hv⟩
  have ha : (‖u‖+‖v‖)/2 ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [norm_nonneg u,norm_nonneg v]
  have hb : ‖u+v‖/2 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · linarith [norm_add_le u v]
  have hmono := hm hb ha (by linarith [norm_add_le u v])
  have hmid := hc.2 hu' hv' (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ)+(1/2 : ℝ)=1)
  have hmid' : scalarPowerCorrection s ((‖u‖+‖v‖)/2) ≤
      (scalarPowerCorrection s ‖u‖+scalarPowerCorrection s ‖v‖)/2 := by
    convert hmid using 1 <;> simp only [smul_eq_mul] <;> ring
  have hp := parallelogram_law_with_norm (𝕜 := ℝ) u v
  have he := hmono.trans hmid'
  unfold scalarPowerCorrection at he
  have hpar := congrArg (fun z : ℝ => (s*(s-1)/8)*z) hp
  nlinarith [hpar]

#print axioms scalarPowerCorrection_convex
#print axioms scalarPowerCorrection_monotone
#print axioms scalar_unit_quadratic_gain

end
end RicciVerification.BanachVertical
