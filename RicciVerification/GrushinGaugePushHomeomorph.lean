module

public import RicciVerification.GrushinPushHomeomorph

/-! Genuine supported pushes for arbitrary nonnegative sublinear gauges.
The topological map is the canonical Tau Ceti supported-push isotopy
(2026 Tau Ceti contributors, Apache-2.0); quantitative bounds reuse this
project's kernel-proved GrushinPush estimates. No graph straightener,
physical tube equivalence, framing or Wu embedding is asserted here. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

 theorem sublinearGauge_growth {μ : E→ℝ}
    (hadd : ∀x y,μ (x+y)≤μ x+μ y)
    (hsmul : ∀r : ℝ,0≤r → ∀x,μ (r•x)=r*μ x)
    (v : E) (hv : μ v<1) (w : E) {r : ℝ} (hr : 0<r) :
    μ (w+r•v)<μ w+r := by
  have h := hadd w (r•v)
  rw [hsmul r hr.le v] at h
  have h' := mul_lt_mul_of_pos_left hv hr
  nlinarith

/-- The actual global supported homeomorphism, not an assumed extension. -/
def gaugePushHomeomorph (μ : E→ℝ) {K : NNReal} (hμ : LipschitzWith K μ)
    (hnon : ∀x,0≤μ x) (hadd : ∀x y,μ (x+y)≤μ x+μ y)
    (hsmul : ∀r : ℝ,0≤r → ∀x,μ (r•x)=r*μ x) (v : E) (hv : μ v<1) : E≃ₜE :=
  (TauCeti.AmbientIsotopy.push μ (0 : E) v hμ.continuous hnon
    (fun w r hr => sublinearGauge_growth hadd hsmul v hv w hr)).finalHomeomorph

variable (μ : E→ℝ) {K : NNReal} (hμ : LipschitzWith K μ)
  (hnon : ∀x,0≤μ x) (hadd : ∀x y,μ (x+y)≤μ x+μ y)
  (hsmul : ∀r : ℝ,0≤r → ∀x,μ (r•x)=r*μ x) (v : E) (hv : μ v<1)

 theorem gaugePushHomeomorph_apply (x : E) :
    gaugePushHomeomorph μ hμ hnon hadd hsmul v hv x=push μ v x := by
  unfold gaugePushHomeomorph
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply,TauCeti.AmbientIsotopy.push_final_apply]
  simp only [vsub_eq_sub,sub_zero,vadd_eq_add,push,pushWeight]

 theorem gaugePushHomeomorph_dist_upper (x y : E) :
    dist (gaugePushHomeomorph μ hμ hnon hadd hsmul v hv x)
      (gaugePushHomeomorph μ hμ hnon hadd hsmul v hv y)≤((K : ℝ)*‖v‖+1)*dist x y := by
  simpa only [gaugePushHomeomorph_apply] using push_dist_upper hμ v x y

 theorem gaugePushHomeomorph_dist_lower (h0 : μ 0=0) (x y : E) :
    dist x y≤(1+(K : ℝ)*‖v‖/(1-μ v))*
      dist (gaugePushHomeomorph μ hμ hnon hadd hsmul v hv x)
        (gaugePushHomeomorph μ hμ hnon hadd hsmul v hv y) := by
  simpa only [gaugePushHomeomorph_apply] using push_inverse_dist_bound hμ h0 hadd hsmul v hv x y

 theorem gaugePushHomeomorph_zero (h0 : μ 0=0) :
    gaugePushHomeomorph μ hμ hnon hadd hsmul v hv 0=v := by
  rw [gaugePushHomeomorph_apply,push,pushWeight,h0]
  simp

 theorem gaugePushHomeomorph_fixed {x : E} (hx : 1≤μ x) :
    gaugePushHomeomorph μ hμ hnon hadd hsmul v hv x=x := by
  rw [gaugePushHomeomorph_apply,push,pushWeight,max_eq_right (sub_nonpos.mpr hx),zero_smul,zero_add]

/-- At one fixed point, changing the displacement vector costs no more than its distance. -/
theorem push_parameter_dist {μ : E→ℝ} (hnon : ∀x,0≤μ x) (v w x : E) :
    dist (push μ v x) (push μ w x)≤dist v w := by
  have h0 : 0≤pushWeight μ x := le_max_right _ _
  have h1 : pushWeight μ x≤1 := max_le (by linarith [hnon x]) (by norm_num)
  rw [dist_eq_norm,show push μ v x-push μ w x=pushWeight μ x•(v-w) by
    unfold push
    rw [smul_sub]
    abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,dist_eq_norm]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (v-w))

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.sublinearGauge_growth
#print axioms RicciVerification.Grushin.Wu.gaugePushHomeomorph
#print axioms RicciVerification.Grushin.Wu.gaugePushHomeomorph_apply
#print axioms RicciVerification.Grushin.Wu.gaugePushHomeomorph_dist_upper
#print axioms RicciVerification.Grushin.Wu.gaugePushHomeomorph_dist_lower
#print axioms RicciVerification.Grushin.Wu.gaugePushHomeomorph_zero
#print axioms RicciVerification.Grushin.Wu.gaugePushHomeomorph_fixed
#print axioms RicciVerification.Grushin.Wu.push_parameter_dist