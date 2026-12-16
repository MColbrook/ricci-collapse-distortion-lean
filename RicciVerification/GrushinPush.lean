module

public import RicciVerification.GrushinGauge

/-! A quantitative straightening move for the Wu construction.
The explicit map is the final vector-space push used by canonical Tau Ceti
Topology.Homotopy.Isotopy.Push (2026 Tau Ceti contributors, Apache-2.0).
We prove both Lipschitz directions from subadditivity, nonnegative scalar
homogeneity and mu(v)<1. A topological isotopy alone would not give these
bounds. No Grushin embedding is assumed or asserted in this module. -/
@[expose] public section
set_option maxHeartbeats 1000000
namespace RicciVerification.Grushin.Wu
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nonnegative displacement weight of a finite polygon push. -/
def pushWeight (μ : E → ℝ) (x : E) : ℝ := max (1-μ x) 0

/-- The actual final push, with centre zero and displacement vector v. -/
def push (μ : E → ℝ) (v x : E) : E := pushWeight μ x • v+x

private theorem weight_diff_le {μ : E → ℝ} {x y : E}
    (h : pushWeight μ y < pushWeight μ x) :
    pushWeight μ x-pushWeight μ y ≤ μ y-μ x := by
  have hy : 1-μ y ≤ pushWeight μ y := le_max_left _ _
  have hy0 : 0 ≤ pushWeight μ y := le_max_right _ _
  by_cases hx : 0 ≤ 1-μ x
  · rw [show pushWeight μ x=1-μ x from max_eq_left hx]
    linarith
  · have hx' : pushWeight μ x=0 := max_eq_right (le_of_not_ge hx)
    rw [hx'] at h
    linarith

/-- The explicit finite push has a global forward distance bound. -/
theorem push_dist_upper {μ : E → ℝ} {K : NNReal} (hμ : LipschitzWith K μ)
    (v x y : E) :
    dist (push μ v x) (push μ v y) ≤ ((K : ℝ)*‖v‖+1)*dist x y := by
  have hw : |pushWeight μ x-pushWeight μ y| ≤ (K : ℝ)*‖x-y‖ := by
    have h1 := abs_max_sub_max_le_abs (1-μ x) (1-μ y) 0
    have h2 := hμ.dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at h2
    have he : |(1-μ x)-(1-μ y)|=|μ x-μ y| := by
      rw [show (1-μ x)-(1-μ y)=-(μ x-μ y) by ring,abs_neg]
    exact (h1.trans_eq he).trans h2
  have he : push μ v x-push μ v y=(x-y)+(pushWeight μ x-pushWeight μ y)•v := by
    simp only [push,sub_smul]
    abel
  rw [dist_eq_norm,dist_eq_norm,he]
  calc
    ‖(x-y)+(pushWeight μ x-pushWeight μ y)•v‖ ≤
        ‖x-y‖+‖(pushWeight μ x-pushWeight μ y)•v‖ := norm_add_le _ _
    _ = ‖x-y‖+|pushWeight μ x-pushWeight μ y| *‖v‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ ((K : ℝ)*‖v‖+1)*‖x-y‖ := by
      nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg v)]

private theorem positive_weight_displacement_le {μ : E → ℝ} {K : NNReal}
    (hμ : LipschitzWith K μ) (h0 : μ 0=0)
    (hadd : ∀ a b, μ (a+b) ≤ μ a+μ b)
    (hsmul : ∀ (r : ℝ), 0 ≤ r → ∀ a, μ (r•a)=r*μ a)
    (v x y : E) (hw : pushWeight μ y < pushWeight μ x) :
    (pushWeight μ x-pushWeight μ y)*(1-μ v) ≤
      (K : ℝ)*‖push μ v x-push μ v y‖ := by
  let a := pushWeight μ x-pushWeight μ y
  let δ := push μ v x-push μ v y
  have ha : 0 ≤ a := (sub_pos.mpr hw).le
  have hxy : y=x+(a•v+(-δ)) := by
    dsimp [a,δ,push]
    rw [sub_smul]
    abel
  have hδ : μ (-δ) ≤ (K : ℝ)*‖δ‖ := by
    have hh := hμ.dist_le_mul (-δ) 0
    rw [Real.dist_eq,h0,sub_zero,dist_zero_right,norm_neg] at hh
    exact (le_abs_self _).trans hh
  have h1 := hadd x (a•v+(-δ))
  rw [← hxy] at h1
  have h2 := hadd (a•v) (-δ)
  rw [hsmul a ha v] at h2
  have h3 := weight_diff_le hw
  change a ≤ μ y-μ x at h3
  change a*(1-μ v) ≤ (K : ℝ)*‖δ‖
  nlinarith

/-- Every finite push has a checked inverse distance bound when mu(v)<1. -/
theorem push_inverse_dist_bound {μ : E → ℝ} {K : NNReal}
    (hμ : LipschitzWith K μ) (h0 : μ 0=0)
    (hadd : ∀ a b, μ (a+b) ≤ μ a+μ b)
    (hsmul : ∀ (r : ℝ), 0 ≤ r → ∀ a, μ (r•a)=r*μ a)
    (v : E) (hv : μ v<1) (x y : E) :
    dist x y ≤ (1+(K : ℝ)*‖v‖/(1-μ v))*dist (push μ v x) (push μ v y) := by
  have hden : 0 < 1-μ v := sub_pos.mpr hv
  have hw : |pushWeight μ x-pushWeight μ y| *(1-μ v) ≤
      (K : ℝ)*‖push μ v x-push μ v y‖ := by
    rcases lt_trichotomy (pushWeight μ x) (pushWeight μ y) with h | h | h
    · rw [abs_of_neg (sub_neg.mpr h)]
      have hh := positive_weight_displacement_le hμ h0 hadd hsmul v y x h
      rw [norm_sub_rev] at hh
      linarith
    · rw [h,sub_self,abs_zero,zero_mul]
      positivity
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact positive_weight_displacement_le hμ h0 hadd hsmul v x y h
  have ha : |pushWeight μ x-pushWeight μ y| ≤
      (K : ℝ)*‖push μ v x-push μ v y‖/(1-μ v) := (le_div_iff₀ hden).2 hw
  have he : x-y=(push μ v x-push μ v y)-(pushWeight μ x-pushWeight μ y)•v := by
    simp only [push,sub_smul]
    abel
  rw [dist_eq_norm,dist_eq_norm,he]
  calc
    ‖(push μ v x-push μ v y)-(pushWeight μ x-pushWeight μ y)•v‖ ≤
        ‖push μ v x-push μ v y‖+‖(pushWeight μ x-pushWeight μ y)•v‖ := norm_sub_le _ _
    _ = ‖push μ v x-push μ v y‖+|pushWeight μ x-pushWeight μ y| *‖v‖ := by
      rw [norm_smul,Real.norm_eq_abs]
    _ ≤ (1+(K : ℝ)*‖v‖/(1-μ v))*‖push μ v x-push μ v y‖ := by
      have hh := mul_le_mul_of_nonneg_right ha (norm_nonneg v)
      calc
        _ ≤ ‖push μ v x-push μ v y‖+
            ((K : ℝ)*‖push μ v x-push μ v y‖/(1-μ v))*‖v‖ := by linarith
        _ = _ := by ring

end
end RicciVerification.Grushin.Wu
