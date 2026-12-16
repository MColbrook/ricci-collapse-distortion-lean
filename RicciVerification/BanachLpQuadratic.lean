/-
Reuse: Tau Ceti contributors' integral_norm_rpow_eq_norm_rpow and real
Holder integral theorem, exact revision c7c4564a2d2b8569c6b0b754ab2de02515355909,
Apache-2.0. All pointwise strong-convexity and singular-weight estimates
are proved in this project's BanachScalar*/BanachQuadraticHolder modules.
-/
module

public import RicciVerification.BanachQuadraticHolder
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import TauCeti.Analysis.MeanInequalities.Pow

/-! Actual original-norm quadratic source modulus for 1<s<=2, on every
measure space, in real or complex scalar Ls and more generally Hilbert-valued
Ls. No BCL inequality, uniform-convexity modulus, or Poincare estimate is an
assumption. The positive constant depends only on the exponent s. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section

lemma two_rpow_pred_mul_two (r : ℝ) : (2 : ℝ)^(r-1)*2 = (2 : ℝ)^r := by
  calc
    _ = (2 : ℝ)^(r-1)*(2 : ℝ)^(1 : ℝ) := by norm_num
    _ = (2 : ℝ)^(r-1+1) := (Real.rpow_add (by norm_num) _ _).symm
    _ = _ := by congr 1; ring

/-- The actual Ls unit-sphere power-two gain, uniformly in the measure
space and target Hilbert dimension, with explicit kappa=(s-1)/16. -/
theorem lp_hasQuadraticPowerConvexity {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (μ : Measure α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (hr1 : 1 < p.toReal) (hr2 : p.toReal ≤ 2) :
    HasPowerConvexity (Lp V p μ) 2 ((p.toReal-1)/16) := by
  intro f g hf hg
  let r := p.toReal
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hint (u : Lp V p μ) : Integrable (fun x => ‖u x‖^r) μ :=
    (Lp.memLp u).integrable_norm_rpow hp0 hpTop
  have hnorm (u : Lp V p μ) : (∫ x, ‖u x‖^r ∂μ) = ‖u‖^r :=
    Lp.integral_norm_rpow_eq_norm_rpow hp0 hpTop u
  let R : α → ℝ := fun x => ‖f x‖+‖g x‖
  let D : α → ℝ := fun x => ‖f x-g x‖
  let W : α → ℝ := fun x => quadraticWeight r (D x) (R x)
  have hD0 (x : α) : 0 ≤ D x := norm_nonneg _
  have hDR (x : α) : D x ≤ R x := norm_sub_le _ _
  have hR0 (x : α) : 0 ≤ R x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hDm : AEStronglyMeasurable D μ :=
    ((Lp.memLp f).aestronglyMeasurable.sub (Lp.memLp g).aestronglyMeasurable).norm
  have hRm : AEStronglyMeasurable R μ :=
    (Lp.memLp f).aestronglyMeasurable.norm.add (Lp.memLp g).aestronglyMeasurable.norm
  have hRpt (x : α) : (R x)^r ≤ (2 : ℝ)^(r-1)*(‖f x‖^r+‖g x‖^r) := by
    dsimp [R]
    exact Real.rpow_add_le_mul_rpow_add_rpow (norm_nonneg (f x)) (norm_nonneg (g x))
      (show 1 ≤ r by dsimp [r]; linarith)
  have hdom := ((hint f).add (hint g)).const_mul ((2 : ℝ)^(r-1))
  have hRp : Integrable (fun x => (R x)^r) μ :=
    hdom.mono_nonneg (hRm.aemeasurable.pow_const r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hR0 x) r)
      (Filter.Eventually.of_forall hRpt)
  have hRpbound : (∫ x, (R x)^r ∂μ) ≤ (2 : ℝ)^r := by
    have hb := integral_mono_ae hRp hdom (Filter.Eventually.of_forall hRpt)
    rw [integral_const_mul] at hb
    try simp only [Pi.add_apply] at hb
    rw [integral_add (hint f) (hint g),hnorm f,hnorm g,hf,hg,
      Real.one_rpow,one_add_one_eq_two,two_rpow_pred_mul_two] at hb
    exact hb
  have hW0 (x : α) : 0 ≤ W x := quadraticWeight_nonneg r (D x) (hR0 x)
  have hWm : AEStronglyMeasurable W μ :=
    ((hDm.aemeasurable.pow_const (2 : ℕ)).mul
      (hRm.aemeasurable.pow_const (r-2))).aestronglyMeasurable
  have hWi : Integrable W μ := hRp.mono_nonneg hWm
    (Filter.Eventually.of_forall hW0)
    (Filter.Eventually.of_forall fun x => quadraticWeight_le_power hr0 (hD0 x) (hDR x))
  have hWeight := quadratic_holder_integral hr1 hr2 hD0 hDR hDm hRm hRp
  have hDint : (∫ x, (D x)^r ∂μ) = ‖f-g‖^r := by
    rw [← hnorm (f-g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx]
    rfl
  rw [hDint] at hWeight
  have hIntW : 0 ≤ ∫ x, W x ∂μ := integral_nonneg hW0
  have hIntR : 0 ≤ ∫ x, (R x)^r ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hR0 x) r
  have hRpower : (∫ x, (R x)^r ∂μ)^((2-r)/r) ≤ 2 := by
    have hβ : 0 ≤ (2-r)/r := by dsimp [r]; positivity
    have hb := Real.rpow_le_rpow hIntR hRpbound hβ
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hb
    have he : r*((2-r)/r)=2-r := by field_simp
    rw [he] at hb
    have hb2 : (2 : ℝ)^(2-r) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (show 2-r ≤ 1 by dsimp [r]; linarith)
    exact hb.trans hb2
  have hDiff : ‖f-g‖^2 ≤ 2*(∫ x, W x ∂μ) := by
    rw [← Real.rpow_mul (norm_nonneg _)] at hWeight
    have he : r*(2/r) = 2 := by field_simp
    rw [he,Real.rpow_two] at hWeight
    have hm := mul_le_mul_of_nonneg_left hRpower hIntW
    exact hWeight.trans (by simpa only [W,mul_comm] using hm)
  have hsum : Integrable (fun x => (‖f x+g x‖/2)^r) μ := by
    have ha := ((Lp.memLp f).add (Lp.memLp g)).integrable_norm_rpow hp0 hpTop
    have he : (fun x => (‖f x+g x‖/2)^r) =
        (fun x => ‖f x+g x‖^r/(2 : ℝ)^r) := by
      funext x
      rw [Real.div_rpow (norm_nonneg _) (by norm_num)]
    rw [he]
    exact ha.div_const _
  have hsumInt : (∫ x, (‖f x+g x‖/2)^r ∂μ) = (‖f+g‖/2)^r := by
    have he : (fun x => (‖f x+g x‖/2)^r) =ᵐ[μ]
        (fun x => ‖(f+g) x‖^r/(2 : ℝ)^r) := by
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx,Real.div_rpow (norm_nonneg _) (by norm_num)]
      rfl
    rw [integral_congr_ae he,integral_div,hnorm (f+g),Real.div_rpow (norm_nonneg _) (by norm_num)]
  have hGain : (r*(r-1)/8)*(∫ x, W x ∂μ) ≤ 1-(‖f+g‖/2)^r := by
    have hpt (x : α) : (r*(r-1)/8)*W x ≤
        (‖f x‖^r+‖g x‖^r)/2-(‖f x+g x‖/2)^r := by
      simpa only [W,D,R,quadraticWeight,r,mul_assoc] using
        scalar_weighted_quadratic_gain hr1 hr2 (f x) (g x)
    have hfirst : Integrable (fun x => (‖f x‖^r+‖g x‖^r)/2) μ := by
      simpa only [Pi.add_apply] using ((hint f).add (hint g)).div_const 2
    have hb := integral_mono_ae (hWi.const_mul (r*(r-1)/8))
      (hfirst.sub hsum) (Filter.Eventually.of_forall hpt)
    try simp only [Pi.add_apply,Pi.sub_apply] at hb
    rw [integral_const_mul,integral_sub hfirst hsum] at hb
    try simp only [Pi.add_apply,Pi.sub_apply] at hb
    rw [integral_div] at hb
    try simp only [Pi.add_apply] at hb
    rw [integral_add (hint f) (hint g),hnorm f,hnorm g,hf,hg,Real.one_rpow,hsumInt] at hb
    norm_num at hb
    exact hb
  have ht := one_add_mul_self_le_rpow_one_add (s := ‖f+g‖/2-1)
    (p := r) (by linarith [norm_nonneg (f+g)]) (by dsimp [r]; linarith)
  rw [show 1+(‖f+g‖/2-1)=‖f+g‖/2 by ring] at ht
  have hscaled := mul_le_mul_of_nonneg_left hDiff
    (show 0 ≤ r*(r-1)/16 by dsimp [r]; positivity)
  have hrpos : 0 < r := hr0
  have hfinal : r*(((r-1)/16)*‖f-g‖^2) ≤ r*(1-‖f+g‖/2) := by nlinarith
  have hb := le_of_mul_le_mul_left hfinal hrpos
  simpa only [Real.rpow_two,r] using hb

#print axioms lp_hasQuadraticPowerConvexity

end
end RicciVerification.BanachVertical
