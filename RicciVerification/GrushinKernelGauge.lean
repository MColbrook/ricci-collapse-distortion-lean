module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Lipschitz Minkowski gauge for a possibly NONCONVEX body with a kernel ball.
The canonical Mathlib gauge/conditional-infimum infrastructure and the proof
pattern of Convex.lipschitzWith_gauge are reused (Mathlib contributors,
Apache-2.0). Global convexity is replaced by the explicitly stronger LOCAL
requirement that every point of the displayed ball is a star center.
Absorption and nonempty infimum candidates are proved from ball inclusion.
This generic tool supplies no actual moving physical section or shell. -/
@[expose] public section
noncomputable section
open Set Metric
open scoped Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

 theorem kernelBall_scaled_add_mem {ρ a k : ℝ}
    (hstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p S)
    (ha : 0<a) (hk : 0≤k) {x e : E} (hx : x∈a • S) (he : e∈k • closedBall (0 : E) ρ) :
    x+e∈(a+k) • S := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨p,hp,rfl⟩ := he
  have hsum : 0<a+k := by linarith
  have hw : k/(a+k)+a/(a+k)=1 := by field_simp [hsum.ne'] <;> ring
  have hm := hstar p hp hu (div_nonneg hk hsum.le) (div_nonneg ha.le hsum.le) hw
  refine ⟨(k/(a+k)) • p+(a/(a+k)) • u,hm,?_⟩
  have h1 : (a+k)*(k/(a+k))=k := by field_simp [hsum.ne'] <;> ring
  have h2 : (a+k)*(a/(a+k))=a := by field_simp [hsum.ne'] <;> ring
  change (a+k) • ((k/(a+k)) • p+(a/(a+k)) • u)=a • u+k • p
  rw [smul_add,smul_smul,smul_smul,h1,h2,add_comm]

 theorem perturbation_mem_norm_scaled_ball {ρ : ℝ} (hρ : 0<ρ) (e : E) :
    e∈(‖e‖/ρ) • closedBall (0 : E) ρ := by
  by_cases he : e=0
  · subst e
    refine ⟨0,?_,by simp⟩
    simpa only [mem_closedBall,dist_self] using hρ.le
  · have hn : 0<‖e‖ := norm_pos_iff.mpr he
    refine ⟨(ρ/‖e‖) • e,?_,?_⟩
    · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hρ.le hn.le),div_mul_cancel₀ _ hn.ne']
    · change (‖e‖/ρ) • ((ρ/‖e‖) • e)=e
      rw [smul_smul]
      have hc : (‖e‖/ρ)*(ρ/‖e‖)=1 := by field_simp [hρ.ne',hn.ne'] <;> ring
      rw [hc,one_smul]

/-- The actual infimum is finite: the positive ball supplies absorption.
The directed comparison uses only proved star-center perturbation inclusion. -/
theorem kernelGauge_le_add_norm {ρ : ℝ} (hρ : 0<ρ)
    (hball : closedBall (0 : E) ρ⊆S)
    (hstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p S) (x y : E) :
    gauge S x≤gauge S y+‖x-y‖/ρ := by
  have habs : Absorbent ℝ S := (absorbent_ball_zero hρ).mono (ball_subset_closedBall.trans hball)
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨a,ha,hay,hya⟩ := exists_lt_of_gauge_lt habs (lt_add_of_pos_right (gauge S y) hε)
  have hm := kernelBall_scaled_add_mem hstar ha (div_nonneg (norm_nonneg _) hρ.le)
    hya (perturbation_mem_norm_scaled_ball hρ (x-y))
  have heq : y+(x-y)=x := by abel
  rw [heq] at hm
  have hg := gauge_le_of_mem (show 0≤a+‖x-y‖/ρ by positivity) hm
  linarith

 theorem kernelGauge_lipschitz {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S) :
    LipschitzWith ρ⁻¹ (gauge S) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  have h := kernelGauge_le_add_norm (show (0 : ℝ)<ρ from hρ) hball hstar x y
  simpa only [NNReal.coe_inv,dist_eq_norm,div_eq_inv_mul] using h

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.kernelBall_scaled_add_mem
#print axioms RicciVerification.Grushin.Wu.perturbation_mem_norm_scaled_ball
#print axioms RicciVerification.Grushin.Wu.kernelGauge_le_add_norm
#print axioms RicciVerification.Grushin.Wu.kernelGauge_lipschitz
