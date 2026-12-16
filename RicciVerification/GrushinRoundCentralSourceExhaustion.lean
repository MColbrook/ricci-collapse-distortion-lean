module

public import RicciVerification.GrushinRoundCentralSourceGeometry

/-! Actual two-sided source exhaustion by central scale1/49 about the
interior fixed point(0,0,1/2). Every ambient real point eventually enters
the open solid cylinder, for arbitrary transverse size and either height
direction. This is source geometry, not an unbounded target embedding. -/
@[expose] public section
noncomputable section
open Set Metric Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundSolidOpenCylinder : Set UnitSpace :=
    {q | ‖crossCoordinates q‖<1 ∧ q 2∈Ioo (0 : ℝ) 1}

 theorem roundSolidOpenCylinder_subset_solid : roundSolidOpenCylinder⊆roundSolidCylinder := by
  intro q hq
  exact ⟨hq.1.le,⟨hq.2.1.le,hq.2.2.le⟩⟩

 theorem roundSolidOpenCylinder_isOpen : IsOpen roundSolidOpenCylinder := by
  exact (isOpen_lt continuous_crossCoordinates.norm continuous_const).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))

 theorem roundCentralSourceCenter_cross : crossCoordinates roundCentralSourceCenter=0 := by
  ext r
  fin_cases r <;> norm_num [roundCentralSourceCenter,stripPoint,crossCoordinates]

 theorem roundCentralSourceCenter_mem_open : roundCentralSourceCenter∈roundSolidOpenCylinder := by
  change ‖crossCoordinates roundCentralSourceCenter‖<1 ∧ roundCentralSourceCenter 2∈Ioo (0 : ℝ) 1
  rw [roundCentralSourceCenter_cross]
  norm_num [roundCentralSourceCenter,stripPoint]

 theorem roundCentralSource_mapsTo_open : MapsTo roundCentralSource roundSolidCylinder roundSolidOpenCylinder := by
  intro q hq
  have hr := roundSourceChildMap_solid_bounds (24 : Fin 49) hq.1 hq.2
  refine ⟨hr.1.trans_lt (by norm_num),?_,?_⟩
  · change (0 : ℝ)<((24 : ℝ)+q 2)/49
    linarith only [hq.2.1]
  · change ((24 : ℝ)+q 2)/49<1
    linarith only [hq.2.2]

 theorem roundCentralSourceCenter_closedBall_quarter :
    closedBall roundCentralSourceCenter (1/4)⊆roundSolidOpenCylinder := by
  intro q hq
  have hd : dist q roundCentralSourceCenter≤(1/4 : ℝ) := mem_closedBall.mp hq
  have hc := crossCoordinates_dist_le q roundCentralSourceCenter
  rw [roundCentralSourceCenter_cross,dist_zero_right] at hc
  have hz := coordinate_abs_sub_le_dist q roundCentralSourceCenter 2
  change |q 2-1/2|≤dist q roundCentralSourceCenter at hz
  have hh := abs_le.mp (hz.trans hd)
  exact ⟨by linarith only [hc,hd],by linarith only [hh.1],by linarith only [hh.2]⟩

 theorem roundCentralSource_iterate_dist (n : ℕ) (q : UnitSpace) :
    dist ((roundCentralSource^[n]) q) roundCentralSourceCenter=(1/49 : ℝ)^n*dist q roundCentralSourceCenter := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      calc
        _ = dist (roundCentralSource ((roundCentralSource^[n]) q)) (roundCentralSource roundCentralSourceCenter) := by
          rw [roundCentralSource_fixed_center]
        _ = (1/49 : ℝ)*dist ((roundCentralSource^[n]) q) roundCentralSourceCenter := roundCentralSource_dist _ _
        _ = _ := by rw [ih,pow_succ];ring

 theorem roundCentralSource_iterate_tendsto (q : UnitSpace) :
    Tendsto (fun n : ℕ => (roundCentralSource^[n]) q) atTop (𝓝 roundCentralSourceCenter) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hp : Tendsto (fun n : ℕ => (1/49 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he := hp.mul_const (dist q roundCentralSourceCenter)
  simpa only [roundCentralSource_iterate_dist,zero_mul] using he

 theorem roundCentralSource_exists_iterate_open (q : UnitSpace) :
    ∃n : ℕ,(roundCentralSource^[n]) q∈roundSolidOpenCylinder := by
  have he : ∀ᶠ n : ℕ in atTop,(roundCentralSource^[n]) q∈roundSolidOpenCylinder :=
    (roundCentralSource_iterate_tendsto q).eventually (roundSolidOpenCylinder_isOpen.mem_nhds roundCentralSourceCenter_mem_open)
  exact he.exists

 theorem roundCentralSource_iterate_mapsTo_solid (n : ℕ) :
    MapsTo (roundCentralSource^[n]) roundSolidCylinder roundSolidCylinder := by
  intro q hq
  induction n with
  | zero => exact hq
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact roundCentralSource_mapsTo_solid ih

 theorem roundSolidSourceChild_central_iterate_apply (n : ℕ) (q : roundSolidCylinder) :
    (((roundSolidSourceChild (24 : Fin 49))^[n]) q : UnitSpace)=(roundCentralSource^[n]) (q : UnitSpace) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply',roundSolidSourceChild_central_apply,ih,Function.iterate_succ_apply']

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundSolidOpenCylinder
#print axioms RicciVerification.Grushin.Wu.roundSolidOpenCylinder_subset_solid
#print axioms RicciVerification.Grushin.Wu.roundSolidOpenCylinder_isOpen
#print axioms RicciVerification.Grushin.Wu.roundCentralSourceCenter_cross
#print axioms RicciVerification.Grushin.Wu.roundCentralSourceCenter_mem_open
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_mapsTo_open
#print axioms RicciVerification.Grushin.Wu.roundCentralSourceCenter_closedBall_quarter
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_iterate_dist
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_iterate_tendsto
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_exists_iterate_open
#print axioms RicciVerification.Grushin.Wu.roundCentralSource_iterate_mapsTo_solid
#print axioms RicciVerification.Grushin.Wu.roundSolidSourceChild_central_iterate_apply
