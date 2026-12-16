module

public import RicciVerification.BlowdownCoupling

/-! Exact scalar suppliers for the escaping-radius moving-basepoint
regime r_i/R_i -> infinity of source Proposition 6.1. All three original
warps have uniformly vanishing relative variation on each bounded radial
window. The actual rescaled Heisenberg coupling tends to zero as well.
No Euclidean or spherical pointed limit is assumed or asserted here. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def sphericalRatio (r u : ℝ) : ℝ := paperF (r*u)/paperF r
 def sphericalModel (z : (ℝ × ℝ) × ℝ) : ℝ := z.2*unitRatio z^(-(1:ℝ)/4)
 abbrev MovingParameter := (ℝ × ℝ) × ℝ
 def movingInput (z : MovingParameter × ℝ) : (ℝ × ℝ) × ℝ :=
    (z.1.1,1+z.1.2*z.2)
 def movingState {ι : Type*} (r scale : ι → ℝ) (i : ι) : MovingParameter :=
    (parameters (r i),scale i/r i)

 theorem sphericalModel_eq {r : ℝ} (hr : r ≠ 0) (u : ℝ) :
    sphericalModel (parameters r,u)=sphericalRatio r u := by
  have hp := (Real.rpow_pos_of_pos (paperU_pos r) (-(1:ℝ)/4)).ne'
  rw [sphericalModel,unitRatio_eq hr,Real.div_rpow (paperU_pos (r*u)).le (paperU_pos r).le]
  unfold sphericalRatio paperF
  field_simp
  <;> ring

 theorem sphericalModel_continuousAt_one : ContinuousAt sphericalModel ((0,0),1) := by
  exact continuousAt_snd.mul ((unitRatio_continuousAt_zero (by norm_num : (0:ℝ)<1)).rpow_const
    (Or.inl (by norm_num [unitRatio])))

 theorem movingInput_continuousAt_zero (v : ℝ) :
    ContinuousAt movingInput ((0 : MovingParameter),v) := by
  unfold movingInput
  fun_prop

 theorem movingInput_zero (v : ℝ) : movingInput ((0 : MovingParameter),v)=((0,0),1) := by
  norm_num [movingInput] <;> rfl

 theorem movingState_tendsto {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0)) :
    Tendsto (movingState r scale) l (𝓝 (0 : MovingParameter)) :=
    (parameters_tendsto.comp hr).prodMk_nhds hrel

 theorem movingRadius_identity {r scale v : ℝ} (hr : r ≠ 0) :
    r*(1+(scale/r)*v)=r+scale*v := by field_simp <;> ring

 theorem moving_horizontalRatio_uniform {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i v => paperA (r i+scale i*v)/paperA (r i)) (fun _ => 1) l K := by
  have hc : ∀ v∈K,ContinuousAt (fun z : MovingParameter × ℝ => horizontalModel (movingInput z)) (0,v) := by
    intro v _
    have hh : ContinuousAt horizontalModel (movingInput (0,v)) := by
      rw [movingInput_zero]
      exact horizontalModel_continuousAt_zero (by norm_num : (0:ℝ)<1)
    exact hh.comp (f := movingInput) (x := ((0 : MovingParameter),v)) (movingInput_continuousAt_zero v)
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun t v => horizontalModel (movingInput (t,v))) (q := (0 : MovingParameter)) hc
  have hs : TendstoUniformlyOn (fun i v => horizontalModel (movingInput (movingState r scale i,v)))
      (fun v => horizontalModel (movingInput (0,v))) l K :=
    fun u hu => movingState_tendsto hr hrel (h u hu)
  have hz : (fun v => horizontalModel (movingInput (0,v)))=(fun _ : ℝ => 1) := by
    funext v
    rw [movingInput_zero]
    exact horizontalModel_zero 1
  rw [hz] at hs
  apply hs.congr
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi v _
  simp only [movingInput,movingState,horizontalModel_eq hi.ne',horizontalRatio,
    movingRadius_identity hi.ne']

 theorem moving_centralRatio_uniform {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i v => paperB (r i+scale i*v)/paperB (r i)) (fun _ => 1) l K := by
  have hc : ∀ v∈K,ContinuousAt (fun z : MovingParameter × ℝ => centralModel (movingInput z)) (0,v) := by
    intro v _
    have hh : ContinuousAt centralModel (movingInput (0,v)) := by
      rw [movingInput_zero]
      exact centralModel_continuousAt_zero (by norm_num : (0:ℝ)<1)
    exact hh.comp (f := movingInput) (x := ((0 : MovingParameter),v)) (movingInput_continuousAt_zero v)
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun t v => centralModel (movingInput (t,v))) (q := (0 : MovingParameter)) hc
  have hs : TendstoUniformlyOn (fun i v => centralModel (movingInput (movingState r scale i,v)))
      (fun v => centralModel (movingInput (0,v))) l K :=
    fun u hu => movingState_tendsto hr hrel (h u hu)
  have hz : (fun v => centralModel (movingInput (0,v)))=(fun _ : ℝ => 1) := by
    funext v
    rw [movingInput_zero]
    simpa only [inv_one] using centralModel_zero (by norm_num : (0:ℝ)<1)
  rw [hz] at hs
  apply hs.congr
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi v _
  simp only [movingInput,movingState,centralModel_eq hi.ne',centralRatio,
    movingRadius_identity hi.ne']

 theorem moving_sphericalRatio_uniform {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i v => paperF (r i+scale i*v)/paperF (r i)) (fun _ => 1) l K := by
  have hc : ∀ v∈K,ContinuousAt (fun z : MovingParameter × ℝ => sphericalModel (movingInput z)) (0,v) := by
    intro v _
    have hh : ContinuousAt sphericalModel (movingInput (0,v)) := by
      rw [movingInput_zero]
      exact sphericalModel_continuousAt_one
    exact hh.comp (f := movingInput) (x := ((0 : MovingParameter),v)) (movingInput_continuousAt_zero v)
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun t v => sphericalModel (movingInput (t,v))) (q := (0 : MovingParameter)) hc
  have hs : TendstoUniformlyOn (fun i v => sphericalModel (movingInput (movingState r scale i,v)))
      (fun v => sphericalModel (movingInput (0,v))) l K :=
    fun u hu => movingState_tendsto hr hrel (h u hu)
  have hz : (fun v => sphericalModel (movingInput (0,v)))=(fun _ : ℝ => 1) := by
    funext v
    norm_num [movingInput,sphericalModel,unitRatio]
  rw [hz] at hs
  apply hs.congr
  filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi v _
  simp only [movingInput,movingState,sphericalModel_eq hi.ne',sphericalRatio,
    movingRadius_identity hi.ne']

 theorem moving_coupling_tendsto_zero {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0)) :
    Tendsto (fun i => scale i*paperB (r i)/(paperA (r i))^2) l (𝓝 0) := by
  have ht := hrel.mul (coupling_tendsto_zero.comp hr)
  have he : ∀ᶠ i in l,(scale i/r i)*coupling (r i)=scale i*paperB (r i)/(paperA (r i))^2 := by
    filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with i hi
    unfold coupling
    field_simp
  simpa only [mul_zero] using ht.congr' he

 /-- The source hypotheses themselves imply both parameters used above. -/
 theorem escaping_radius_parameters {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop) :
    Tendsto r l atTop ∧ Tendsto (fun i => scale i/r i) l (𝓝 0) := by
  have he : ∀ᶠ i in l,scale i≤r i := by
    filter_upwards [hscale.eventually (eventually_gt_atTop (0:ℝ)),
      hescape.eventually (eventually_ge_atTop (1:ℝ))] with i hs hi
    exact (one_le_div hs).mp hi
  refine ⟨tendsto_atTop_mono' l he hscale,?_⟩
  simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp hescape

#print axioms moving_horizontalRatio_uniform
#print axioms moving_centralRatio_uniform
#print axioms moving_sphericalRatio_uniform
#print axioms moving_coupling_tendsto_zero
#print axioms escaping_radius_parameters

end
end RicciVerification.Blowdown
