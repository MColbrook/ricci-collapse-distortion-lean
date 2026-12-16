module

public import RicciVerification.L1CentralUpper
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! True global square-root central upper bound for every finite source
graph. At small shifts use the actual last-stage derivative, at large
shifts use the actual height, and in between choose a genuine geometric
insertion scale and use the actual old-stage plus tail estimate. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sourceLipScale_mul_sq_le (C : ℝ) (hC : 0 ≤ C) (α ρ : ℕ)
    (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) {u : ℝ} (hu : 0 < u)
    (hp : (ρ : ℝ)^i ≤ 1/((α : ℝ)*u)) :
    sourceLipScale C ρ i*u^2 ≤ (14*C/(ρ : ℝ))*(u/(α : ℝ)) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hh : (ρ : ℝ)^i*(α : ℝ)*u ≤ 1 := by
    have hb := (le_div_iff₀ (mul_pos ha hu)).1 hp
    nlinarith only [hb]
  calc
    _ = ((14*C/(ρ : ℝ))*(u/(α : ℝ)))*((ρ : ℝ)^i*(α : ℝ)*u) := by
      unfold sourceLipScale
      field_simp [ha.ne',hr.ne'] <;> ring
    _ ≤ ((14*C/(ρ : ℝ))*(u/(α : ℝ)))*1 :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := mul_one _

lemma inverse_sourceScale_le_sqrt (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ)
    (i : ℕ) {u : ℝ} (hu : 0 < u) (hp : 1/((α : ℝ)*u) < (ρ : ℝ)^(i+1)) :
    4/((α : ℝ)^2*(ρ : ℝ)^i) ≤ (4*(ρ : ℝ))*(u/(α : ℝ)) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hh : 1 ≤ (ρ : ℝ)*u*((α : ℝ)*(ρ : ℝ)^i) := by
    have hb := (div_lt_iff₀ (mul_pos ha hu)).1 hp
    rw [pow_succ] at hb
    nlinarith only [hb]
  have hd : 1/((α : ℝ)*(ρ : ℝ)^i) ≤ (ρ : ℝ)*u :=
    (div_le_iff₀ (mul_pos ha (pow_pos hr i))).2 hh
  calc
    _ = (4/(α : ℝ))*(1/((α : ℝ)*(ρ : ℝ)^i)) := by
      field_simp [ha.ne',hr.ne'] <;> ring
    _ ≤ (4/(α : ℝ))*((ρ : ℝ)*u) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-- Actual central upper modulus, uniform in every real shift and every
finite stage; no stage-dependent vertical constant occurs in the result. -/
theorem sourceTorusOscillation_sqrt_upper (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (n : ℕ) (t : ℝ) :
    torusCentralOscillation (sourceGraph α ρ hα hρ n) t ≤
      (14*C/(ρ : ℝ)+4*(ρ : ℝ)+4)*(Real.sqrt |t|/(α : ℝ)) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hr1 : (1 : ℝ) < ρ := by exact_mod_cast (show 1 < ρ by omega)
  let u := Real.sqrt |t|
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u^2 = |t| := Real.sq_sqrt (abs_nonneg t)
  have hcoef : 0 ≤ 14*C/(ρ : ℝ) := by positivity
  have hdirect : torusCentralOscillation (sourceGraph α ρ hα hρ n) t ≤ sourceLipScale C ρ n*u^2 := by
    rw [hu2]
    apply torusCentralOscillation_le_of_real_bound
    intro q
    have hh := graph_function_vertical_variation
      (graphPeriodize (sourceGraph α ρ hα hρ n))
      ((graphPeriodize_contDiff _).differentiable (by simp))
      (sourceGraphPeriodize_vertical_bound C hC hβx hβz α ρ hα hρ hρ2 hscale n)
      q.1 (q.2+t) q.2
    simpa only [add_sub_cancel_left] using hh
  change torusCentralOscillation (sourceGraph α ρ hα hρ n) t ≤
    (14*C/(ρ : ℝ)+4*(ρ : ℝ)+4)*(u/(α : ℝ))
  by_cases hu : u = 0
  · simpa only [hu,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_div] using hdirect
  have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
  by_cases hlarge : 1/(α : ℝ) ≤ u
  · have hh : torusCentralOscillation (sourceGraph α ρ hα hρ n) t ≤ 4/(α : ℝ)^2 := by
      apply torusCentralOscillation_le_of_real_bound
      intro q
      rw [graphPeriodize_eq_fract,graphPeriodize_eq_fract]
      have hb := norm_sub_le
        (sourceGraph α ρ hα hρ n (Int.fract (q.1),Int.fract (q.2+t)))
        (sourceGraph α ρ hα hρ n (Int.fract q.1,Int.fract q.2))
      simp only [Real.norm_eq_abs] at hb
      exact hb.trans ((add_le_add (sourceGraph_height α ρ hα hρ hρ2 n _)
        (sourceGraph_height α ρ hα hρ hρ2 n _)).trans_eq (by ring))
    have hb : 4/(α : ℝ)^2 ≤ 4*(u/(α : ℝ)) := by
      calc
        _ = (4/(α : ℝ))*(1/(α : ℝ)) := by field_simp [ha.ne'] <;> ring
        _ ≤ (4/(α : ℝ))*u := mul_le_mul_of_nonneg_left hlarge (by positivity)
        _ = _ := by ring
    exact hh.trans (hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · have hau : (α : ℝ)*u < 1 := by
      have hb := (lt_div_iff₀ ha).1 (lt_of_not_ge hlarge)
      nlinarith only [hb]
    let x : ℝ := 1/((α : ℝ)*u)
    have hx : 1 ≤ x := (le_div_iff₀ (mul_pos ha hup)).2 (by nlinarith only [hau])
    by_cases hlast : (ρ : ℝ)^n ≤ x
    · have hb := sourceLipScale_mul_sq_le C hC α ρ hα hρ n hup hlast
      exact hdirect.trans (hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    · obtain ⟨i,hi,hnext⟩ := exists_nat_pow_near hx hr1
      have hin : i ≤ n := by
        by_contra hn
        have hp : (ρ : ℝ)^n ≤ (ρ : ℝ)^i :=
          pow_le_pow_right₀ (le_of_lt hr1) (show n ≤ i by omega)
        exact hlast (hp.trans hi)
      have hb := sourceTorusOscillation_stage_upper C hC hβx hβz α ρ hα hρ hρ2 hscale hin t
      rw [←hu2] at hb
      have hd := sourceLipScale_mul_sq_le C hC α ρ hα hρ i hup hi
      have ht := inverse_sourceScale_le_sqrt α ρ hα hρ i hup hnext
      calc
        _ ≤ sourceLipScale C ρ i*u^2+4/((α : ℝ)^2*(ρ : ℝ)^i) := hb
        _ ≤ (14*C/(ρ : ℝ))*(u/(α : ℝ))+(4*(ρ : ℝ))*(u/(α : ℝ)) := add_le_add hd ht
        _ ≤ _ := by nlinarith [div_nonneg hu0 ha.le]

#print axioms sourceLipScale_mul_sq_le
#print axioms inverse_sourceScale_le_sqrt
#print axioms sourceTorusOscillation_sqrt_upper

end
end RicciVerification.L1Endpoint
