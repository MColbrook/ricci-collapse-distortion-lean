module

public import RicciVerification.GrushinKernelGaugeRescale

/-! Quantitative radial ratio maps in true normed real spaces. A source
Lipschitz scalar vanishing atzero is divided by a positive linear-lower-bound
target scalar. Zero endpoints are paid separately; no sphere normalization,
convexity or numerical denominator assumption is hidden. These generic
bounds will be specialized to the already checked actual kernel gauges. -/
@[expose] public section
noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

 theorem radialRatio_abs_bound {f g U l n : ℝ} (hU : 0≤U) (hl : 0<l) (hn : 0<n)
    (hf : |f|≤U*n) (hg : l*n≤g) : |f/g|≤U/l := by
  have hgp : 0<g := (mul_pos hl hn).trans_le hg
  rw [abs_div,abs_of_pos hgp]
  apply (div_le_iff₀ hgp).2
  calc
    _ ≤ U*n := hf
    _ = (U/l)*(l*n) := by field_simp [hl.ne'] <;> ring
    _ ≤ (U/l)*g := mul_le_mul_of_nonneg_left hg (div_nonneg hU hl.le)

 variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

 def radialRatioRescale (f g : E→ℝ) (x : E) : E := (f x/g x) • x

 theorem radialRatioRescale_norm_bound (f g : E→ℝ) {U l : ℝ} (hU : 0≤U) (hl : 0<l)
    (hf : ∀x,|f x|≤U*‖x‖) (hg : ∀x,l*‖x‖≤g x) (x : E) :
    ‖radialRatioRescale f g x‖≤(U/l)*‖x‖ := by
  by_cases hx : x=0
  · subst x
    simp [radialRatioRescale]
  · rw [radialRatioRescale,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (radialRatio_abs_bound hU hl (norm_pos_iff.mpr hx) (hf x) (hg x)) (norm_nonneg x)

 theorem radialRatioRescale_difference_of_ne_zero (f g : E→ℝ) {U V l : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hl : 0<l)
    (hf : ∀x,|f x|≤U*‖x‖) (hg : ∀x,l*‖x‖≤g x)
    (hfd : ∀x y,|f x-f y|≤U*‖x-y‖) (hgd : ∀x y,|g x-g y|≤V*‖x-y‖)
    (x y : E) (hx : x≠0) (hy : y≠0) :
    ‖radialRatioRescale f g x-radialRatioRescale f g y‖≤
      (2*(U/l)+(U/l)*(V/l))*‖x-y‖ := by
  let ax := f x/g x
  let ay := f y/g y
  let D := ‖x-y‖
  have hgx : 0<g x := (mul_pos hl (norm_pos_iff.mpr hx)).trans_le (hg x)
  have hgy : 0<g y := (mul_pos hl (norm_pos_iff.mpr hy)).trans_le (hg y)
  have hay : |ay|≤U/l := radialRatio_abs_bound hU hl (norm_pos_iff.mpr hy) (hf y) (hg y)
  have hrx : ‖x‖/g x≤1/l := by
    apply (div_le_div_iff₀ hgx hl).2
    nlinarith only [hg x]
  have hfD : |f x-f y|≤U*D := hfd x y
  have hgD : |g y-g x|≤V*D := by simpa only [D,norm_sub_rev] using hgd y x
  have he : ax-ay=(f x-f y+ay*(g y-g x))/g x := by
    dsimp only [ax,ay]
    field_simp [hgx.ne',hgy.ne'] <;> ring
  have ha : |ax-ay|≤(|f x-f y|+|ay| * |g y-g x|)/g x := by
    rw [he,abs_div,abs_of_pos hgx]
    apply div_le_div_of_nonneg_right _ hgx.le
    simpa only [abs_mul] using abs_add_le (f x-f y) (ay*(g y-g x))
  have hsum : |f x-f y|+|ay| * |g y-g x|≤U*D+(U/l)*(V*D) :=
    add_le_add hfD (mul_le_mul hay hgD (abs_nonneg _) (div_nonneg hU hl.le))
  have haN : |ax-ay| * ‖x‖≤((U+(U/l)*V)/l)*D := by
    calc
      _ ≤ ((|f x-f y|+|ay| * |g y-g x|)/g x)*‖x‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg x)
      _ = (|f x-f y|+|ay| * |g y-g x|)*(‖x‖/g x) := by ring
      _ ≤ (U*D+(U/l)*(V*D))*(1/l) := mul_le_mul hsum hrx
        (div_nonneg (norm_nonneg x) hgx.le) (by dsimp only [D];positivity)
      _ = _ := by ring
  change ‖ax • x-ay • y‖≤(2*(U/l)+(U/l)*(V/l))*D
  rw [show ax • x-ay • y=(ax-ay) • x+ay • (x-y) by rw [sub_smul,smul_sub];abel]
  calc
    _ ≤ ‖(ax-ay) • x‖+‖ay • (x-y)‖ := norm_add_le _ _
    _ = |ax-ay| * ‖x‖+|ay| * D := by simp only [norm_smul,Real.norm_eq_abs,D]
    _ ≤ ((U+(U/l)*V)/l)*D+(U/l)*D :=
      add_le_add haN (mul_le_mul_of_nonneg_right hay (norm_nonneg _))
    _ = _ := by ring

 theorem radialRatioRescale_difference (f g : E→ℝ) {U V l : ℝ}
    (hU : 0≤U) (hV : 0≤V) (hl : 0<l) (hf0 : f 0=0)
    (hg : ∀x,l*‖x‖≤g x)
    (hfd : ∀x y,|f x-f y|≤U*‖x-y‖) (hgd : ∀x y,|g x-g y|≤V*‖x-y‖)
    (x y : E) : ‖radialRatioRescale f g x-radialRatioRescale f g y‖≤
      (2*(U/l)+(U/l)*(V/l))*‖x-y‖ := by
  have hf (p : E) : |f p|≤U*‖p‖ := by
    have h := hfd p 0
    simpa only [hf0,sub_zero] using h
  have hC : U/l≤2*(U/l)+(U/l)*(V/l) := by
    have h1 := div_nonneg hU hl.le
    have h2 := mul_nonneg h1 (div_nonneg hV hl.le)
    linarith only [h1,h2]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [radialRatioRescale,smul_zero,zero_sub,norm_neg]
    exact (radialRatioRescale_norm_bound f g hU hl hf hg y).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg y))
  · rcases eq_or_ne y 0 with rfl | hy
    · simp only [radialRatioRescale,smul_zero,sub_zero]
      exact (radialRatioRescale_norm_bound f g hU hl hf hg x).trans
        (mul_le_mul_of_nonneg_right hC (norm_nonneg x))
    · exact radialRatioRescale_difference_of_ne_zero f g hU hV hl hf hg hfd hgd x y hx hy

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.radialRatio_abs_bound
#print axioms RicciVerification.Grushin.Wu.radialRatioRescale_norm_bound
#print axioms RicciVerification.Grushin.Wu.radialRatioRescale_difference_of_ne_zero
#print axioms RicciVerification.Grushin.Wu.radialRatioRescale_difference
