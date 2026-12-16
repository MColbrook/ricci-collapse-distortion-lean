module

public import RicciVerification.GrushinKernelGaugeRescale

/-! Varying nonconvex kernel-body gauge estimates from actual pointwise
approximation witnesses. The gauge infimum comparison follows canonical
Mathlib positive-scale approximation (Mathlib contributors, Apache-2.0).
A moving physical section must supply ALL displayed kernel-ball and
approximation hypotheses. No such geometry is assumed discharged here. -/
@[expose] public section
noncomputable section
open Set Metric
open scoped Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S T : Set E}

 theorem gauge_le_mul_gauge_of_unit_bound (habs : Absorbent ℝ S) {C : ℝ} (hC : 0≤C)
    (hunit : ∀u∈S,gauge T u≤C) (x : E) : gauge T x≤C*gauge S x := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hC1 : 0<C+1 := by linarith
  obtain ⟨a,ha,hay,u,hu,he⟩ := exists_lt_of_gauge_lt habs
    (lt_add_of_pos_right (gauge S x) (div_pos hε hC1))
  change a • u=x at he
  have hscale : gauge T x≤a*C := by
    rw [←he,gauge_smul_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (hunit u hu) ha.le
  have hm := mul_le_mul_of_nonneg_right hay.le hC
  have herr : (ε/(C+1))*C<ε := by
    calc
      _ = ε*C/(C+1) := by ring
      _ < _ := (div_lt_iff₀ hC1).mpr (by nlinarith)
  nlinarith

 theorem kernelGauge_directed_difference_of_approx {ρ ε : ℝ} (hρ : 0<ρ) (hε : 0≤ε)
    (hsball : closedBall (0 : E) ρ⊆S)
    (htball : closedBall (0 : E) ρ⊆T)
    (htstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p T)
    (hST : ∀u∈S,∃v∈T,‖u-v‖≤ε) (x : E) :
    gauge T x-gauge S x≤(ε/ρ)*(‖x‖/ρ) := by
  have hunit (u : E) (hu : u∈S) : gauge T u≤1+ε/ρ := by
    obtain ⟨v,hv,he⟩ := hST u hu
    have hg := kernelGauge_le_add_norm hρ htball htstar u v
    have hgv := gauge_le_one_of_mem hv
    have hd := div_le_div_of_nonneg_right he hρ.le
    linarith
  have habs : Absorbent ℝ S := (absorbent_ball_zero hρ).mono (ball_subset_closedBall.trans hsball)
  have hc : 0≤ε/ρ := div_nonneg hε hρ.le
  have hcomp := gauge_le_mul_gauge_of_unit_bound habs (show 0≤1+ε/ρ by linarith) hunit x
  have hupper : gauge S x≤‖x‖/ρ := by
    rw [←gauge_ball hρ.le]
    exact gauge_mono (absorbent_ball_zero hρ) (ball_subset_closedBall.trans hsball) x
  have hm := mul_le_mul_of_nonneg_left hupper hc
  nlinarith

 theorem kernelGauge_abs_difference_of_approx {ρ ε : ℝ} (hρ : 0<ρ) (hε : 0≤ε)
    (hsball : closedBall (0 : E) ρ⊆S)
    (hsstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p S)
    (htball : closedBall (0 : E) ρ⊆T)
    (htstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p T)
    (hST : ∀u∈S,∃v∈T,‖u-v‖≤ε) (hTS : ∀v∈T,∃u∈S,‖v-u‖≤ε) (x : E) :
    |gauge S x-gauge T x|≤(ε/ρ)*(‖x‖/ρ) := by
  have h1 := kernelGauge_directed_difference_of_approx hρ hε hsball htball htstar hST x
  have h2 := kernelGauge_directed_difference_of_approx hρ hε htball hsball hsstar hTS x
  exact abs_le.mpr ⟨by linarith,h2⟩

 theorem kernelGauge_family_difference {Z : Type*} [PseudoMetricSpace Z]
    (B : Z→Set E) {ρ K : ℝ} (hρ : 0<ρ) (hK : 0≤K)
    (hball : ∀z,closedBall (0 : E) ρ⊆B z)
    (hstar : ∀z,∀p∈closedBall (0 : E) ρ,StarConvex ℝ p (B z))
    (hmove : ∀z w,∀u∈B z,∃v∈B w,‖u-v‖≤K*dist z w) (z w : Z) (x : E) :
    |gauge (B z) x-gauge (B w) x|≤((K*dist z w)/ρ)*(‖x‖/ρ) := by
  apply kernelGauge_abs_difference_of_approx hρ (mul_nonneg hK dist_nonneg)
    (hball z) (hstar z) (hball w) (hstar w) (hmove z w)
  intro v hv
  obtain ⟨u,hu,he⟩ := hmove w z v hv
  exact ⟨u,hu,by simpa only [dist_comm w z] using he⟩

 theorem kernelGauge_family_point_difference {Z : Type*} [PseudoMetricSpace Z]
    (B : Z→Set E) {ρ K : ℝ} (hρ : 0<ρ) (hK : 0≤K)
    (hball : ∀z,closedBall (0 : E) ρ⊆B z)
    (hstar : ∀z,∀p∈closedBall (0 : E) ρ,StarConvex ℝ p (B z))
    (hmove : ∀z w,∀u∈B z,∃v∈B w,‖u-v‖≤K*dist z w) (z w : Z) (x y : E) :
    |gauge (B z) x-gauge (B w) y|≤‖x-y‖/ρ+((K*dist z w)/ρ)*(‖y‖/ρ) := by
  have hg1 := kernelGauge_le_add_norm hρ (hball z) (hstar z) x y
  have hg2 := kernelGauge_le_add_norm hρ (hball z) (hstar z) y x
  rw [norm_sub_rev y x] at hg2
  have hxy : |gauge (B z) x-gauge (B z) y|≤‖x-y‖/ρ := abs_le.mpr ⟨by linarith,by linarith⟩
  have hzw := kernelGauge_family_difference B hρ hK hball hstar hmove z w y
  have ht : |gauge (B z) x-gauge (B w) y|≤
      |gauge (B z) x-gauge (B z) y|+|gauge (B z) y-gauge (B w) y| := by
    calc
      _ = |(gauge (B z) x-gauge (B z) y)+(gauge (B z) y-gauge (B w) y)| := by congr 1;ring
      _ ≤ _ := abs_add_le _ _
  linarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.gauge_le_mul_gauge_of_unit_bound
#print axioms RicciVerification.Grushin.Wu.kernelGauge_directed_difference_of_approx
#print axioms RicciVerification.Grushin.Wu.kernelGauge_abs_difference_of_approx
#print axioms RicciVerification.Grushin.Wu.kernelGauge_family_difference
#print axioms RicciVerification.Grushin.Wu.kernelGauge_family_point_difference
