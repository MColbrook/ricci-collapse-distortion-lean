module

public import RicciVerification.MovingBlowdownTensor
public import RicciVerification.FlatBlowdownCoordinates
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Operator.NormedSpace

/-! True uniform operator-norm convergence of the actual moving pullback
tensor to the literal Euclidean quadratic form on every compact coordinate
set in the escaping-radius regime. The model is identified with the actual
metric tensor, and no ambient distance convergence is assumed. -/
@[expose] public section
open Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 abbrev MovingTensorParameter := MovingParameter × ℝ
 def movingTensorParameters (r R : ℝ) : MovingTensorParameter := ((parameters r,R/r),movingCoupling r R)
 def movingTheta (m : ℕ) (z : MovingTensorParameter × Reduced.Space m) : Reduced.Space m →L[ℝ] ℝ :=
    Cartesian.dz 0 m-z.1.2 • ∑i,z.2.2.1 i • Cartesian.dy 0 m i
 def movingTensorModel (m : ℕ) (z : MovingTensorParameter × Reduced.Space m) :
    Reduced.Space m →L[ℝ] Reduced.Space m →L[ℝ] ℝ :=
    Cartesian.squareCovector (Cartesian.du 0 m 0)+
      horizontalModel (movingInput (z.1.1,Reduced.radial z.2))^2 • horizontalPair m+
      centralModel (movingInput (z.1.1,Reduced.radial z.2))^2 • Cartesian.squareCovector (movingTheta m z)

 theorem movingTheta_apply {m : ℕ} (z : MovingTensorParameter × Reduced.Space m) (v : Reduced.Space m) :
    movingTheta m z v=v.2.2.2-z.1.2*∑i,z.2.2.1 i*v.2.2.1 i := by
  simp [movingTheta,Cartesian.dz,Cartesian.dy,Finset.mul_sum]

 theorem movingTensorModel_apply {m : ℕ} (z : MovingTensorParameter × Reduced.Space m) (v w : Reduced.Space m) :
    movingTensorModel m z v w=Reduced.radial v*Reduced.radial w+
      horizontalModel (movingInput (z.1.1,Reduced.radial z.2))^2*
        ((∑i,v.2.1 i*w.2.1 i)+∑i,v.2.2.1 i*w.2.2.1 i)+
      centralModel (movingInput (z.1.1,Reduced.radial z.2))^2*
        ((v.2.2.2-z.1.2*∑i,z.2.2.1 i*v.2.2.1 i)*
          (w.2.2.2-z.1.2*∑i,z.2.2.1 i*w.2.2.1 i)) := by
  simp [movingTensorModel,Cartesian.squareCovector,Cartesian.du,Reduced.radial,horizontalPair_apply,movingTheta_apply]

 theorem movingTensor_eq_model {m : ℕ} {r R : ℝ} (hr : r≠0) (hR : R≠0) (q : Reduced.Space m) :
    movingTensor m r R q=movingTensorModel m (movingTensorParameters r R,q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [movingTensor_apply hR,movingTensorModel_apply]
  simp only [movingTensorParameters,movingInput,horizontalModel_eq hr,centralModel_eq hr,
    horizontalRatio,centralRatio,movingRadius_identity hr,movingA,movingB]

 theorem movingTensorModel_zero {m : ℕ} (q : Reduced.Space m) : movingTensorModel m (0,q)=flatTensor m := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [movingTensorModel_apply,flatTensor_apply]
  change Reduced.radial v*Reduced.radial w+
    horizontalModel (movingInput ((0 : MovingParameter),Reduced.radial q))^2*
      ((∑i,v.2.1 i*w.2.1 i)+∑i,v.2.2.1 i*w.2.2.1 i)+
    centralModel (movingInput ((0 : MovingParameter),Reduced.radial q))^2*
      ((v.2.2.2-(0 : ℝ)*∑i,q.2.1 i*v.2.2.1 i)*(w.2.2.2-(0 : ℝ)*∑i,q.2.1 i*w.2.2.1 i))=_
  rw [movingInput_zero,horizontalModel_zero,centralModel_zero (by norm_num : (0 : ℝ)<1)]
  simp

 theorem movingTensorModel_continuousAt_zero {m : ℕ} (q : Reduced.Space m) :
    ContinuousAt (movingTensorModel m) (0,q) := by
  have harg : ContinuousAt (fun z : MovingTensorParameter × Reduced.Space m =>
      movingInput (z.1.1,Reduced.radial z.2)) (0,q) := by
    unfold movingInput Reduced.radial
    fun_prop
  have hAat : ContinuousAt horizontalModel (movingInput ((0 : MovingParameter),Reduced.radial q)) := by
    rw [movingInput_zero]
    exact horizontalModel_continuousAt_zero (by norm_num : (0 : ℝ)<1)
  have hBat : ContinuousAt centralModel (movingInput ((0 : MovingParameter),Reduced.radial q)) := by
    rw [movingInput_zero]
    exact centralModel_continuousAt_zero (by norm_num : (0 : ℝ)<1)
  have hA := hAat.comp (f := fun z : MovingTensorParameter × Reduced.Space m =>
    movingInput (z.1.1,Reduced.radial z.2)) (x := (0,q)) harg
  have hB := hBat.comp (f := fun z : MovingTensorParameter × Reduced.Space m =>
    movingInput (z.1.1,Reduced.radial z.2)) (x := (0,q)) harg
  rw [continuousAt_clm_apply]
  intro v
  rw [continuousAt_clm_apply]
  intro w
  simp only [movingTensorModel_apply]
  have hv : ContinuousAt (fun z : MovingTensorParameter × Reduced.Space m =>
    v.2.2.2-z.1.2*∑i,z.2.2.1 i*v.2.2.1 i) (0,q) := by fun_prop
  have hw : ContinuousAt (fun z : MovingTensorParameter × Reduced.Space m =>
    w.2.2.2-z.1.2*∑i,z.2.2.1 i*w.2.2.1 i) (0,q) := by fun_prop
  exact (continuousAt_const.add ((hA.pow 2).mul continuousAt_const)).add ((hB.pow 2).mul (hv.mul hw))

 theorem movingTensorParameters_tendsto {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0)) :
    Tendsto (fun i => movingTensorParameters (r i) (scale i)) l (𝓝 0) := by
  exact (movingState_tendsto hr hrel).prodMk_nhds (moving_coupling_tendsto_zero hr hrel)

 theorem movingTensor_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {r scale : ι → ℝ} {m : ℕ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hscale : ∀ᶠ i in l,scale i≠0) {K : Set (Reduced.Space m)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i q => movingTensor m (r i) (scale i) q) (fun _ => flatTensor m) l K := by
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun t q => movingTensorModel m (t,q)) (q := (0 : MovingTensorParameter))
    (fun q _ => movingTensorModel_continuousAt_zero q)
  have hs : TendstoUniformlyOn (fun i q => movingTensorModel m (movingTensorParameters (r i) (scale i),q))
      (fun q => movingTensorModel m (0,q)) l K :=
    fun U hU => movingTensorParameters_tendsto hr hrel (h U hU)
  have hh := hs.congr (by
    filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ)),hscale] with i hi hR q _
    exact (movingTensor_eq_model hi.ne' hR q).symm)
  exact hh.congr_right (fun q _ => movingTensorModel_zero q)

 theorem escaping_movingTensor_uniform {ι : Type*} {l : Filter ι} {r scale : ι → ℝ} {m : ℕ}
    (hscale : Tendsto scale l atTop) (hescape : Tendsto (fun i => r i/scale i) l atTop)
    {K : Set (Reduced.Space m)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i q => movingTensor m (r i) (scale i) q) (fun _ => flatTensor m) l K := by
  obtain ⟨hr,hrel⟩ := escaping_radius_parameters hscale hescape
  exact movingTensor_tendstoUniformlyOn hr hrel
    ((hscale.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hi => hi.ne') hK

#print axioms movingTensor_eq_model
#print axioms movingTensorModel_zero
#print axioms movingTensorModel_continuousAt_zero
#print axioms movingTensorParameters_tendsto
#print axioms movingTensor_tendstoUniformlyOn
#print axioms escaping_movingTensor_uniform
end
end RicciVerification.Blowdown
