module

public import RicciVerification.GrushinRoundSolidCapIterations

/-! Full filled cap values for the ACTUAL coupled limit, including the
axis. Limit passage uses the previously proved convergence, not a gluing
axiom. The L exit is the actual affine reflection of the common entry.
Continuity and quarter equivariance of the cap profile remain separate. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem roundSolidLimit_cap_zero_height (k : Bool) (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit k (roundSolidCapPoint x hx false) 2=0 := by
  have ht := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).tendsto _).comp
    (roundSolidLimit_tendsto k (roundSolidCapPoint x hx false))
  have he : (fun n : ℕ => roundSolidApprox n k (roundSolidCapPoint x hx false) 2)=fun _ => (0 : ℝ) :=
    funext (fun n => roundSolidApprox_cap_zero_height n k x hx)
  change Tendsto (fun n : ℕ => roundSolidApprox n k (roundSolidCapPoint x hx false) 2) atTop
    (𝓝 (roundSolidLimit k (roundSolidCapPoint x hx false) 2)) at ht
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

 theorem roundSolidLimit_cap_zero_prototypes (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit true (roundSolidCapPoint x hx false)=
      roundSolidLimit false (roundSolidCapPoint x hx false) := by
  have ht := roundSolidLimit_tendsto true (roundSolidCapPoint x hx false)
  have he : (fun n : ℕ => roundSolidApprox n true (roundSolidCapPoint x hx false))=
      fun n => roundSolidApprox n false (roundSolidCapPoint x hx false) :=
    funext (fun n => roundSolidApprox_cap_zero_prototypes n x hx)
  rw [he] at ht
  exact tendsto_nhds_unique ht (roundSolidLimit_tendsto false (roundSolidCapPoint x hx false))

 theorem roundSolidLimit_I_caps_cross (x : CrossSpace) (hx : ‖x‖≤1) :
    crossCoordinates (roundSolidLimit false (roundSolidCapPoint x hx false))=
      crossCoordinates (roundSolidLimit false (roundSolidCapPoint x hx true)) := by
  have h0 := (continuous_crossCoordinates.tendsto _).comp
    (roundSolidLimit_tendsto false (roundSolidCapPoint x hx false))
  have h1 := (continuous_crossCoordinates.tendsto _).comp
    (roundSolidLimit_tendsto false (roundSolidCapPoint x hx true))
  have he : (fun n : ℕ => crossCoordinates (roundSolidApprox n false (roundSolidCapPoint x hx false)))=
      fun n => crossCoordinates (roundSolidApprox n false (roundSolidCapPoint x hx true)) :=
    funext (fun n => roundSolidApprox_I_caps_cross n x hx)
  change Tendsto (fun n : ℕ => crossCoordinates (roundSolidApprox n false (roundSolidCapPoint x hx false))) atTop
    (𝓝 (crossCoordinates (roundSolidLimit false (roundSolidCapPoint x hx false)))) at h0
  rw [he] at h0
  exact tendsto_nhds_unique h0 h1

 theorem roundSolidLimit_I_cap_one_height (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit false (roundSolidCapPoint x hx true) 2=7 := by
  have hp : Tendsto (fun n : ℕ => (1/7 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hg : Tendsto (fun n : ℕ => (7 : ℝ)*(1/7 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hp
  have ht : Tendsto (fun n : ℕ => roundSolidApprox n false (roundSolidCapPoint x hx true) 2) atTop (𝓝 (7 : ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hg
    intro n
    simpa only [Real.dist_eq] using roundSolidApprox_I_cap_one_height_error n x hx
  have hl := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).tendsto _).comp
    (roundSolidLimit_tendsto false (roundSolidCapPoint x hx true))
  exact tendsto_nhds_unique hl ht

 def roundSolidCapProfile (x : CrossSpace) (hx : ‖x‖≤1) : CrossSpace :=
    crossCoordinates (roundSolidLimit false (roundSolidCapPoint x hx false))

 theorem roundSolidLimit_I_cap_zero (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit false (roundSolidCapPoint x hx false)=joinCrossHeight (roundSolidCapProfile x hx) 0 := by
  calc
    _ = joinCrossHeight (crossCoordinates (roundSolidLimit false (roundSolidCapPoint x hx false)))
        (roundSolidLimit false (roundSolidCapPoint x hx false) 2) := (joinCrossHeight_crossCoordinates _).symm
    _ = _ := by rw [roundSolidLimit_cap_zero_height];rfl

 theorem roundSolidLimit_I_cap_one (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit false (roundSolidCapPoint x hx true)=joinCrossHeight (roundSolidCapProfile x hx) 7 := by
  calc
    _ = joinCrossHeight (crossCoordinates (roundSolidLimit false (roundSolidCapPoint x hx true)))
        (roundSolidLimit false (roundSolidCapPoint x hx true) 2) := (joinCrossHeight_crossCoordinates _).symm
    _ = _ := by rw [roundSolidLimit_I_cap_one_height,← roundSolidLimit_I_caps_cross];rfl

 theorem roundSolidLimit_L_cap_zero (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit true (roundSolidCapPoint x hx false)=joinCrossHeight (roundSolidCapProfile x hx) 0 := by
  rw [roundSolidLimit_cap_zero_prototypes,roundSolidLimit_I_cap_zero]

 theorem roundSolidLimit_L_cap_one_reflection (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit true (roundSolidCapPoint x hx true)=
      lBlockReflection (roundSolidLimit false (roundSolidCapPoint x hx false)) := by
  by_cases hr : (1/49 : ℝ)≤‖x‖
  · rw [roundSolidLimit_fixed true _,roundSolidRefine_L_cap_one_leaf _ x hx hr,
      roundSolidLimit_fixed false (roundSolidCapPoint x hx false),roundSolidRefine_cap_zero_leaf _ false x hx hr]
  · have hr' : ‖x‖<(1/49 : ℝ) := lt_of_not_ge hr
    let y := (49 : ℝ) • x
    have hy : ‖y‖≤1 := roundSolidCap_scaled_norm x hr'.le
    have h0 := congrArg (fun v : CrossSpace => v 0) (roundSolidLimit_I_caps_cross y hy)
    have h1 := congrArg (fun v : CrossSpace => v 1) (roundSolidLimit_I_caps_cross y hy)
    change roundSolidLimit false (roundSolidCapPoint y hy false) 0=
      roundSolidLimit false (roundSolidCapPoint y hy true) 0 at h0
    change roundSolidLimit false (roundSolidCapPoint y hy false) 1=
      roundSolidLimit false (roundSolidCapPoint y hy true) 1 at h1
    have hz := roundSolidLimit_I_cap_one_height y hy
    have he := (roundSolidLimit_fixed false (roundSolidCapPoint x hx false)).trans
      (roundSolidRefine_cap_zero_inner _ false x hx hr')
    have ht := (roundSolidLimit_fixed true (roundSolidCapPoint x hx true)).trans
      (roundSolidRefine_cap_one_inner _ true x hx hr')
    rw [he,ht]
    change stripPoint (roundSolidLimit false (roundSolidCapPoint y hy true) 0/7)
      (5/2+roundSolidLimit false (roundSolidCapPoint y hy true) 2/7)
      (7/2-roundSolidLimit false (roundSolidCapPoint y hy true) 1/7)=
      lBlockReflection (stripPoint (roundSolidLimit false (roundSolidCapPoint y hy false) 0/7)
        (roundSolidLimit false (roundSolidCapPoint y hy false) 1/7)
        (roundSolidLimit false (roundSolidCapPoint y hy false) 2/7))
    rw [hz,roundSolidLimit_cap_zero_height,h0,h1]
    ext r
    fin_cases r <;> norm_num [stripPoint,lBlockReflection] <;> ring

 theorem roundSolidLimit_L_cap_one (x : CrossSpace) (hx : ‖x‖≤1) :
    roundSolidLimit true (roundSolidCapPoint x hx true)=
      lBlockReflection (joinCrossHeight (roundSolidCapProfile x hx) 0) := by
  rw [roundSolidLimit_L_cap_one_reflection,roundSolidLimit_I_cap_zero]

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_zero_height
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_cap_zero_prototypes
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_I_caps_cross
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_I_cap_one_height
#print axioms RicciVerification.Grushin.Wu.roundSolidCapProfile
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_I_cap_zero
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_I_cap_one
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_L_cap_zero
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_L_cap_one_reflection
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_L_cap_one
