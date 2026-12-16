module

public import RicciVerification.InfiniteMovingTensor
import Mathlib.Tactic.FunProp

/-! True uniform convergence of the concrete moving bilinear field in
literal Euclidean coordinates when paperF(r)/R tends to infinity.
Every parameter and scalar ratio is the actual source quantity; the
joint model is identified with the field by a proved equality. Ambient
distance and native source-energy conclusions are separate bridges. -/
@[expose] public section
open Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

abbrev InfiniteTensorParameter := MovingTensorParameter × ℝ
 def infiniteTensorState (r R : ℝ) : InfiniteTensorParameter :=
    (movingTensorParameters r R,R/paperF r)
 def infiniteTensorModel (p m : ℕ) (z : InfiniteTensorParameter × InfiniteFlatSpace p m) :
    InfiniteFlatSpace p m →L[ℝ] InfiniteFlatSpace p m →L[ℝ] ℝ :=
    (movingTensorModel m (z.1.1,infiniteReducedCoordinates p m z.2)).bilinearComp
      (infiniteReducedCoordinates p m) (infiniteReducedCoordinates p m)+
    (sphericalModel (movingInput (z.1.1.1,Reduced.radial (infiniteReducedCoordinates p m z.2))))^2 •
      (sphereStereoTensor p (z.1.2 • infiniteAngularCoordinates p m z.2)).bilinearComp
        (infiniteAngularCoordinates p m) (infiniteAngularCoordinates p m)

 theorem infiniteTensorModel_apply (p m : ℕ) (z : InfiniteTensorParameter × InfiniteFlatSpace p m)
    (v w : InfiniteFlatSpace p m) :
    infiniteTensorModel p m z v w=
      movingTensorModel m (z.1.1,infiniteReducedCoordinates p m z.2)
        (infiniteReducedCoordinates p m v) (infiniteReducedCoordinates p m w)+
      (sphericalModel (movingInput (z.1.1.1,Reduced.radial (infiniteReducedCoordinates p m z.2))))^2*
        sphereStereoTensor p (z.1.2 • infiniteAngularCoordinates p m z.2)
          (infiniteAngularCoordinates p m v) (infiniteAngularCoordinates p m w) := rfl

 theorem infiniteTensorModel_zero (p m : ℕ) (q : InfiniteFlatSpace p m) :
    infiniteTensorModel p m (0,q)=innerSL ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [infiniteTensorModel_apply]
  simp only [Prod.fst_zero,Prod.snd_zero,zero_smul,sphereStereoTensor_zero,movingInput_zero]
  rw [movingTensorModel_zero]
  have hs : sphericalModel ((0,0),1)=1 := by norm_num [sphericalModel,unitRatio]
  rw [hs,one_pow,one_mul]
  change inner ℝ (flatCoordinates m (infiniteReducedCoordinates p m v))
    (flatCoordinates m (infiniteReducedCoordinates p m w))+
      inner ℝ (infiniteAngularCoordinates p m v) (infiniteAngularCoordinates p m w)=inner ℝ v w
  rw [infiniteReducedCoordinates_flat,infiniteReducedCoordinates_flat]
  change inner ℝ ((infiniteCoordinates p m).symm v).1 ((infiniteCoordinates p m).symm w).1+
    inner ℝ ((infiniteCoordinates p m).symm v).2 ((infiniteCoordinates p m).symm w).2=inner ℝ v w
  have h := infiniteCoordinates_inner p m ((infiniteCoordinates p m).symm v) ((infiniteCoordinates p m).symm w)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm

 theorem infiniteTensorModel_continuousAt_zero (p m : ℕ) (q : InfiniteFlatSpace p m) :
    ContinuousAt (infiniteTensorModel p m) (0,q) := by
  have hb := (movingTensorModel_continuousAt_zero (infiniteReducedCoordinates p m q)).comp
    (f := fun z : InfiniteTensorParameter × InfiniteFlatSpace p m => (z.1.1,infiniteReducedCoordinates p m z.2))
    (x := (0,q)) (by fun_prop)
  have harg : ContinuousAt (fun z : InfiniteTensorParameter × InfiniteFlatSpace p m =>
      movingInput (z.1.1.1,Reduced.radial (infiniteReducedCoordinates p m z.2))) (0,q) := by
    unfold movingInput Reduced.radial
    fun_prop
  have hsAt : ContinuousAt sphericalModel
      (movingInput ((0 : MovingParameter),Reduced.radial (infiniteReducedCoordinates p m q))) := by
    rw [movingInput_zero]
    exact sphericalModel_continuousAt_one
  have hs := hsAt.comp
    (f := fun z : InfiniteTensorParameter × InfiniteFlatSpace p m =>
      movingInput (z.1.1.1,Reduced.radial (infiniteReducedCoordinates p m z.2))) (x := (0,q)) harg
  have ht : Continuous (fun z : InfiniteTensorParameter × InfiniteFlatSpace p m =>
      sphereStereoTensor p (z.1.2 • infiniteAngularCoordinates p m z.2)) :=
    (sphereStereoTensor_continuous p).comp
      (continuous_fst.snd.smul ((infiniteAngularCoordinates p m).continuous.comp continuous_snd))
  rw [continuousAt_clm_apply]
  intro v
  rw [continuousAt_clm_apply]
  intro w
  simp only [infiniteTensorModel_apply]
  exact ((hb.clm_apply continuousAt_const).clm_apply continuousAt_const).add
    ((hs.pow 2).mul ((ht.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const))

 theorem infiniteSphereCoefficient_eq_model (p m : ℕ) {r : ℝ} (hr : r≠0) (R : ℝ)
    (q : InfiniteFlatSpace p m) :
    paperF (Reduced.radial (movingSphereBase m r R (infiniteBaseCoordinates p m q)))/paperF r=
      sphericalModel (movingInput ((parameters r,R/r),Reduced.radial (infiniteReducedCoordinates p m q))) := by
  rw [movingInput,sphericalModel_eq hr,sphericalRatio,movingRadius_identity hr]
  rfl

 theorem infiniteMovingTensor_eq_model (p m : ℕ) {r R : ℝ} (hr : r≠0) (hR : R≠0)
    (q : InfiniteFlatSpace p m) :
    infiniteMovingTensor p m r R q=infiniteTensorModel p m (infiniteTensorState r R,q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [infiniteMovingTensor_apply,infiniteTensorModel_apply,movingTensor_eq_model hr hR,
    infiniteSphereCoefficient_eq_model p m hr]
  rfl

 theorem infiniteTensorState_tendsto {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hSphere : Tendsto (fun i => paperF (r i)/scale i) l atTop) :
    Tendsto (fun i => infiniteTensorState (r i) (scale i)) l (𝓝 (0 : InfiniteTensorParameter)) := by
  have hη : Tendsto (fun i => scale i/paperF (r i)) l (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp hSphere
  exact (movingTensorParameters_tendsto hr hrel).prodMk_nhds hη

 theorem infiniteMovingTensor_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {r scale : ι → ℝ}
    (p m : ℕ) (hr : Tendsto r l atTop) (hrel : Tendsto (fun i => scale i/r i) l (𝓝 0))
    (hSphere : Tendsto (fun i => paperF (r i)/scale i) l atTop)
    (hscale : ∀ᶠ i in l,scale i≠0) {K : Set (InfiniteFlatSpace p m)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i q => infiniteMovingTensor p m (r i) (scale i) q) (fun _ => innerSL ℝ) l K := by
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun z q => infiniteTensorModel p m (z,q)) (q := (0 : InfiniteTensorParameter))
    (fun q _ => infiniteTensorModel_continuousAt_zero p m q)
  have hs : TendstoUniformlyOn
      (fun i q => infiniteTensorModel p m (infiniteTensorState (r i) (scale i),q))
      (fun q => infiniteTensorModel p m (0,q)) l K :=
    fun U hU => infiniteTensorState_tendsto hr hrel hSphere (h U hU)
  have ha := hs.congr (by
    filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ)),hscale] with i hi hR q _
    exact (infiniteMovingTensor_eq_model p m hi.ne' hR q).symm)
  exact ha.congr_right (fun q _ => infiniteTensorModel_zero p m q)

#print axioms infiniteTensorModel_zero
#print axioms infiniteTensorModel_continuousAt_zero
#print axioms infiniteSphereCoefficient_eq_model
#print axioms infiniteMovingTensor_eq_model
#print axioms infiniteTensorState_tendsto
#print axioms infiniteMovingTensor_tendstoUniformlyOn
end
end RicciVerification.Blowdown
