module

public import RicciVerification.GrushinKernelGauge

/-! Exact gauge sublevels/frontier of a closed body with a kernel ball.
Mathlib's gauge approximation and closure-limit proof are reused with
attribution (Mathlib contributors, Apache-2.0). Their convexity hypothesis
is replaced by the explicitly proved star-center condition, and continuity
comes from the preceding kernel-ball estimate. No body is assumed convex.
No physical moving-section identification or shell is supplied here. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
open scoped Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x : E}

 theorem starGauge_lt_one_mem (hstar : StarConvex ℝ (0 : E) S)
    (habs : Absorbent ℝ S) (hx : gauge S x<1) : x∈S := by
  obtain ⟨a,ha,ha1,u,hu,rfl⟩ := exists_lt_of_gauge_lt habs hx
  exact hstar.smul_mem hu ha.le ha1.le

 theorem starGauge_le_one_mem_closure (hstar : StarConvex ℝ (0 : E) S)
    (habs : Absorbent ℝ S) (hx : gauge S x≤1) : x∈closure S := by
  have h : ∀ᶠ r : ℝ in 𝓝[<] 1,r • x∈S := by
    filter_upwards [Ico_mem_nhdsLT one_pos] with r hr
    apply starGauge_lt_one_mem hstar habs
    rw [gauge_smul_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 hx).trans_lt hr.2
  refine mem_closure_of_tendsto ?_ h
  exact Filter.Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (one_smul _ _)) inf_le_left

 theorem starGauge_eq_one_mem_frontier (hstar : StarConvex ℝ (0 : E) S)
    (habs : Absorbent ℝ S) (hx : gauge S x=1) : x∈frontier S := by
  exact ⟨starGauge_le_one_mem_closure hstar habs hx.le,
    fun hi => (interior_subset_gauge_lt_one S hi).out.ne hx⟩

 theorem kernelGauge_le_one_iff_mem {ρ : ℝ} (hρ : 0<ρ)
    (hball : closedBall (0 : E) ρ⊆S)
    (hstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p S) (hclosed : IsClosed S) :
    gauge S x≤1 ↔ x∈S := by
  have habs : Absorbent ℝ S := (absorbent_ball_zero hρ).mono (ball_subset_closedBall.trans hball)
  have hs : StarConvex ℝ (0 : E) S := hstar 0 (by simpa using hρ.le)
  exact ⟨fun hx => hclosed.closure_eq ▸ starGauge_le_one_mem_closure hs habs hx,gauge_le_one_of_mem⟩

 theorem kernelGauge_lt_one_iff_mem_interior {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S) :
    gauge S x<1 ↔ x∈interior S := by
  have hρ' : (0 : ℝ)<ρ := hρ
  have habs : Absorbent ℝ S := (absorbent_ball_zero hρ').mono (ball_subset_closedBall.trans hball)
  have hs : StarConvex ℝ (0 : E) S := hstar 0 (by simpa using hρ'.le)
  have hopen : IsOpen {y : E | gauge S y<1} :=
    isOpen_lt (kernelGauge_lipschitz hρ hball hstar).continuous continuous_const
  constructor
  · intro hx
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (hopen.mem_nhds hx) (fun y hy => starGauge_lt_one_mem hs habs hy)
  · exact fun hi => (interior_subset_gauge_lt_one S hi).out

 theorem kernelGauge_eq_one_iff_mem_frontier {ρ : NNReal} (hρ : 0<ρ)
    (hball : closedBall (0 : E) (ρ : ℝ)⊆S)
    (hstar : ∀p∈closedBall (0 : E) (ρ : ℝ),StarConvex ℝ p S) (hclosed : IsClosed S) :
    gauge S x=1 ↔ x∈frontier S := by
  constructor
  · intro hx
    have hs : StarConvex ℝ (0 : E) S := hstar 0 (by simpa using (show (0 : ℝ)≤ρ from ρ.coe_nonneg))
    have habs : Absorbent ℝ S := (absorbent_ball_zero (show (0 : ℝ)<ρ from hρ)).mono
      (ball_subset_closedBall.trans hball)
    exact starGauge_eq_one_mem_frontier hs habs hx
  · intro hx
    have hin : x∈S := hclosed.closure_eq ▸ hx.1
    have hle := gauge_le_one_of_mem hin
    have hnot : ¬gauge S x<1 := fun ht => hx.2 ((kernelGauge_lt_one_iff_mem_interior hρ hball hstar).mp ht)
    exact le_antisymm hle (not_lt.mp hnot)

 theorem kernelGauge_norm_upper {ρ : ℝ} (hρ : 0<ρ)
    (hball : closedBall (0 : E) ρ⊆S)
    (hstar : ∀p∈closedBall (0 : E) ρ,StarConvex ℝ p S) (x : E) :
    gauge S x≤‖x‖/ρ := by
  simpa only [gauge_zero,sub_zero,zero_add] using kernelGauge_le_add_norm hρ hball hstar x 0

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.starGauge_lt_one_mem
#print axioms RicciVerification.Grushin.Wu.starGauge_le_one_mem_closure
#print axioms RicciVerification.Grushin.Wu.starGauge_eq_one_mem_frontier
#print axioms RicciVerification.Grushin.Wu.kernelGauge_le_one_iff_mem
#print axioms RicciVerification.Grushin.Wu.kernelGauge_lt_one_iff_mem_interior
#print axioms RicciVerification.Grushin.Wu.kernelGauge_eq_one_iff_mem_frontier
#print axioms RicciVerification.Grushin.Wu.kernelGauge_norm_upper
