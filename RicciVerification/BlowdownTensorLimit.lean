module

public import RicciVerification.BlowdownRescaling
public import RicciVerification.BlowdownCoupling
public import RicciVerification.CompactTensorComparison
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Uniform convergence of the actual rescaled radial--Heisenberg tensor
on compact positive-radius sets to du²+dX²+dY²+u⁻²dZ². The rescaled
tensor is defined from the original metric and the actual linear derivative;
the joint model is identified with it by a proved equality. This does not
assert distance convergence across the singular completed boundary. -/
@[expose] public section
open Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 abbrev Parameter := (ℝ × ℝ) × ℝ
 def state (R : ℝ) : Parameter := (parameters R,coupling R)
 def horizontalPair (m : ℕ) : Reduced.Space m →L[ℝ] Reduced.Space m →L[ℝ] ℝ :=
    (∑ i,Cartesian.squareCovector (Cartesian.dx 0 m i))+
      ∑ i,Cartesian.squareCovector (Cartesian.dy 0 m i)
 def scaledTheta (m : ℕ) (z : Parameter × Reduced.Space m) : Reduced.Space m →L[ℝ] ℝ :=
    Cartesian.dz 0 m-z.1.2 • ∑ i,z.2.2.1 i • Cartesian.dy 0 m i
 def tensorModel (m : ℕ) (z : Parameter × Reduced.Space m) :
    Reduced.Space m →L[ℝ] Reduced.Space m →L[ℝ] ℝ :=
    Cartesian.squareCovector (Cartesian.du 0 m 0)+
      horizontalModel (z.1.1,Reduced.radial z.2)^2 • horizontalPair m+
      centralModel (z.1.1,Reduced.radial z.2)^2 • Cartesian.squareCovector (scaledTheta m z)
 def limitTensor (m : ℕ) (q : Reduced.Space m) :
    Reduced.Space m →L[ℝ] Reduced.Space m →L[ℝ] ℝ :=
    Cartesian.squareCovector (Cartesian.du 0 m 0)+horizontalPair m+
      (Reduced.radial q)⁻¹^2 • Cartesian.squareCovector (Cartesian.dz 0 m)
 def rescaledTensor (m : ℕ) (R : ℝ) (q : Reduced.Space m) :
    Reduced.Space m →L[ℝ] Reduced.Space m →L[ℝ] ℝ :=
    R⁻¹^2 • (Cartesian.metricTensor (rescaling m R q)).bilinearComp (rescaling m R) (rescaling m R)

 theorem state_tendsto : Tendsto state atTop (𝓝 (0 : Parameter)) :=
    parameters_tendsto.prodMk_nhds coupling_tendsto_zero

 theorem scaledTheta_apply {m : ℕ} (z : Parameter × Reduced.Space m) (v : Reduced.Space m) :
    scaledTheta m z v=v.2.2.2-z.1.2*∑ i,z.2.2.1 i*v.2.2.1 i := by
  simp [scaledTheta,Cartesian.dz,Cartesian.dy,Finset.mul_sum]

 theorem horizontalPair_apply {m : ℕ} (v w : Reduced.Space m) :
    horizontalPair m v w=(∑ i,v.2.1 i*w.2.1 i)+∑ i,v.2.2.1 i*w.2.2.1 i := by
  simp [horizontalPair,Cartesian.squareCovector,Cartesian.dx,Cartesian.dy]

 theorem tensorModel_apply {m : ℕ} (z : Parameter × Reduced.Space m) (v w : Reduced.Space m) :
    tensorModel m z v w=Reduced.radial v*Reduced.radial w+
      horizontalModel (z.1.1,Reduced.radial z.2)^2*((∑ i,v.2.1 i*w.2.1 i)+∑ i,v.2.2.1 i*w.2.2.1 i)+
      centralModel (z.1.1,Reduced.radial z.2)^2*
        ((v.2.2.2-z.1.2*∑ i,z.2.2.1 i*v.2.2.1 i)*
          (w.2.2.2-z.1.2*∑ i,z.2.2.1 i*w.2.2.1 i)) := by
  simp [tensorModel,Cartesian.squareCovector,Cartesian.du,Reduced.radial,
    horizontalPair_apply,scaledTheta_apply]

 theorem limitTensor_apply {m : ℕ} (q v w : Reduced.Space m) :
    limitTensor m q v w=Reduced.radial v*Reduced.radial w+
      ((∑ i,v.2.1 i*w.2.1 i)+∑ i,v.2.2.1 i*w.2.2.1 i)+
      (Reduced.radial q)⁻¹^2*(v.2.2.2*w.2.2.2) := by
  simp [limitTensor,Cartesian.squareCovector,Cartesian.du,Cartesian.dz,Reduced.radial,horizontalPair_apply]

 theorem rescaledTensor_eq_model {m : ℕ} {R : ℝ} (hR : R ≠ 0) (q : Reduced.Space m) :
    rescaledTensor m R q=tensorModel m (state R,q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change R⁻¹^2*Cartesian.metricTensor (rescaling m R q) (rescaling m R v) (rescaling m R w)=_
  rw [rescaling_metricTensor hR,tensorModel_apply]
  simp only [state,horizontalModel_eq hR,centralModel_eq hR]

 theorem tensorModel_zero {m : ℕ} (q : Reduced.Space m) (hq : 0 < Reduced.radial q) :
    tensorModel m (0,q)=limitTensor m q := by
  change tensorModel m (((0,0),0),q)=limitTensor m q
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [tensorModel_apply,limitTensor_apply]
  simp only [horizontalModel_zero,centralModel_zero hq,
    one_pow,one_mul,zero_mul,sub_zero]

 theorem tensorModel_continuousAt_zero {m : ℕ} (q : Reduced.Space m) (hq : 0 < Reduced.radial q) :
    ContinuousAt (tensorModel m) (0,q) := by
  have hr : Continuous (fun q : Reduced.Space m => Reduced.radial q) :=
    (Cartesian.du 0 m 0).continuous
  have harg : ContinuousAt (fun z : Parameter × Reduced.Space m => (z.1.1,Reduced.radial z.2)) (0,q) :=
    continuousAt_fst.fst.prodMk (hr.continuousAt.comp continuousAt_snd)
  have hA : ContinuousAt (fun z : Parameter × Reduced.Space m =>
      horizontalModel (z.1.1,Reduced.radial z.2)) (0,q) :=
    (horizontalModel_continuousAt_zero hq).comp
      (f := fun z : Parameter × Reduced.Space m => (z.1.1,Reduced.radial z.2)) (x := (0,q)) harg
  have hB : ContinuousAt (fun z : Parameter × Reduced.Space m =>
      centralModel (z.1.1,Reduced.radial z.2)) (0,q) :=
    (centralModel_continuousAt_zero hq).comp
      (f := fun z : Parameter × Reduced.Space m => (z.1.1,Reduced.radial z.2)) (x := (0,q)) harg
  rw [continuousAt_clm_apply]
  intro v
  rw [continuousAt_clm_apply]
  intro w
  simp only [tensorModel_apply]
  have hv : ContinuousAt (fun z : Parameter × Reduced.Space m =>
      v.2.2.2-z.1.2*∑ i,z.2.2.1 i*v.2.2.1 i) (0,q) := by fun_prop
  have hw : ContinuousAt (fun z : Parameter × Reduced.Space m =>
      w.2.2.2-z.1.2*∑ i,z.2.2.1 i*w.2.2.1 i) (0,q) := by fun_prop
  exact (continuousAt_const.add ((hA.pow 2).mul continuousAt_const)).add
    ((hB.pow 2).mul (hv.mul hw))

 theorem limitTensor_continuousAt {m : ℕ} (q : Reduced.Space m) (hq : 0 < Reduced.radial q) :
    ContinuousAt (limitTensor m) q := by
  have hr : ContinuousAt (fun q : Reduced.Space m => Reduced.radial q) q :=
    (Cartesian.du 0 m 0).continuous.continuousAt
  rw [continuousAt_clm_apply]
  intro v
  rw [continuousAt_clm_apply]
  intro w
  simp only [limitTensor_apply]
  exact continuousAt_const.add (((hr.inv₀ hq.ne').pow 2).mul continuousAt_const)
 theorem limitTensor_positive {m : ℕ} (q v : Reduced.Space m)
    (hq : 0 < Reduced.radial q) (hv : v ≠ 0) : 0 < limitTensor m q v v := by
  rw [limitTensor_apply]
  have hX : 0 ≤ ∑ i,v.2.1 i*v.2.1 i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hY : 0 ≤ ∑ i,v.2.2.1 i*v.2.2.1 i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hc : 0 < (Reduced.radial q)⁻¹^2 := sq_pos_of_pos (inv_pos.mpr hq)
  have hZ := mul_nonneg hc.le (mul_self_nonneg v.2.2.2)
  apply lt_of_le_of_ne (add_nonneg (add_nonneg (mul_self_nonneg _) (add_nonneg hX hY)) hZ)
  intro hz
  have hr0 : Reduced.radial v=0 := by nlinarith [mul_self_nonneg (Reduced.radial v)]
  have hx0 : (∑ i,v.2.1 i*v.2.1 i)=0 := by nlinarith [mul_self_nonneg (Reduced.radial v)]
  have hy0 : (∑ i,v.2.2.1 i*v.2.2.1 i)=0 := by nlinarith [mul_self_nonneg (Reduced.radial v)]
  have hz0 : v.2.2.2=0 := by
    have hh : (Reduced.radial q)⁻¹^2*(v.2.2.2*v.2.2.2)=0 := by nlinarith
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc.ne')
  have hu : v.1=0 := by
    funext i
    change v.1 i=0
    have hi : i=(0:Fin (0+1)) := by apply Fin.ext; omega
    simpa only [Reduced.radial,hi] using hr0
  have hx : v.2.1=0 := by
    funext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j∈Finset.univ) => mul_self_nonneg (v.2.1 j))).mp hx0 i (Finset.mem_univ i))
  have hy : v.2.2.1=0 := by
    funext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j∈Finset.univ) => mul_self_nonneg (v.2.2.1 j))).mp hy0 i (Finset.mem_univ i))
  exact hv (Prod.ext hu (Prod.ext hx (Prod.ext hy hz0)))

 /-- Operator-norm uniform convergence of the actual full pullback tensor. -/
 theorem rescaledTensor_tendstoUniformlyOn {m : ℕ} {K : Set (Reduced.Space m)}
    (hK : IsCompact K) (hKpos : ∀ q∈K,0 < Reduced.radial q) :
    TendstoUniformlyOn (rescaledTensor m) (limitTensor m) atTop K := by
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun t q => tensorModel m (t,q)) (q := (0 : Parameter))
    (fun q hq => tensorModel_continuousAt_zero q (hKpos q hq))
  have hs : TendstoUniformlyOn (fun R q => tensorModel m (state R,q))
      (fun q => tensorModel m (0,q)) atTop K := fun u hu => state_tendsto (h u hu)
  have hh := hs.congr (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR q _
    exact (rescaledTensor_eq_model hR.ne' q).symm)
  exact hh.congr_right (fun q hq => tensorModel_zero q (hKpos q hq))

 /-- No positivity or coercivity of the limit tensor is assumed. -/
 theorem rescaledTensor_eventually_relative_bounds {m : ℕ} {K : Set (Reduced.Space m)}
    (hK : IsCompact K) (hKpos : ∀ q∈K,0 < Reduced.radial q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,∀ q∈K,∀ v : Reduced.Space m,
      (1-ε)*limitTensor m q v v≤rescaledTensor m R q v v ∧
        rescaledTensor m R q v v≤(1+ε)*limitTensor m q v v :=
    Geometry.compact_tensor_bounds_of_tendstoUniformlyOn hK (limitTensor m)
      (fun q hq => (limitTensor_continuousAt q (hKpos q hq)).continuousWithinAt)
      (fun q hq v hv => limitTensor_positive q v (hKpos q hq) hv)
      (rescaledTensor m) (rescaledTensor_tendstoUniformlyOn hK hKpos) hε

#print axioms rescaledTensor_eq_model
#print axioms limitTensor_positive
#print axioms rescaledTensor_tendstoUniformlyOn
#print axioms rescaledTensor_eventually_relative_bounds

end
end RicciVerification.Blowdown
