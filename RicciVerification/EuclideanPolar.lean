module

public import RicciVerification.CompactMeridian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Genuine native polar-coordinate differential onto Euclidean space.
The angular manifold is the canonical standard round sphere, its tangent
map is the actual subtype differential, and the differential is proved
surjective off the axis. Reuses Mathlib/Tau Ceti sphere and product
manifold APIs; no metric or chart-surjectivity hypothesis is postulated. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section
attribute [local instance] Compact.angularDimension

 def euclideanPolar {p : ℕ} (a : Compact.LatitudeDomain p) : Cartesian.AngularAmbient p :=
    a.1 • (a.2 : Cartesian.AngularAmbient p)

 theorem euclideanPolar_contMDiff (p : ℕ) :
    ContMDiff (Compact.latitudeModel p) 𝓘(ℝ,Cartesian.AngularAmbient p) ∞ (@euclideanPolar p) :=
  contMDiff_fst.smul (contMDiff_coe_sphere.comp contMDiff_snd)

 theorem euclideanPolar_mvfderiv {p : ℕ} (a : Compact.LatitudeDomain p)
    (v : TangentSpace (Compact.latitudeModel p) a) :
    mvfderiv (Compact.latitudeModel p) euclideanPolar a v =
      a.1 • Cartesian.sphereInclusionTangent a.2 v.2+
        v.1 • (a.2 : Cartesian.AngularAmbient p) := by
  have hR : MDifferentiableAt (Compact.latitudeModel p) 𝓘(ℝ,ℝ) Prod.fst a :=
    (contMDiff_fst (n := (1 : ℕ∞ω))).mdifferentiableAt one_ne_zero
  have hU : MDifferentiableAt (Compact.latitudeModel p) 𝓘(ℝ,Cartesian.AngularAmbient p)
      ((Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) ∘ Prod.snd) a :=
    ((contMDiff_coe_sphere (n := p) (m := 1)).comp contMDiff_snd).mdifferentiableAt one_ne_zero
  have hr : mvfderiv (Compact.latitudeModel p) (Prod.fst : Compact.LatitudeDomain p → ℝ) a v = v.1 := by
    change mfderiv (Compact.latitudeModel p) 𝓘(ℝ,ℝ) Prod.fst a v = v.1
    rw [mfderiv_fst]
    rfl
  have h := congrArg (fun L => L v) (mvfderiv_smul hR hU)
  change mvfderiv (Compact.latitudeModel p)
    ((Prod.fst : Compact.LatitudeDomain p → ℝ) •
      ((Subtype.val : Cartesian.RoundSphere p → Cartesian.AngularAmbient p) ∘ Prod.snd)) a v = _
  rw [h]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  rw [TauCeti.mvfderiv_comp_snd_apply,hr]
  rfl
 theorem euclideanPolar_mvfderiv_kernel {p : ℕ} (a : Compact.LatitudeDomain p) (ha : 0 < a.1)
    (v : TangentSpace (Compact.latitudeModel p) a)
    (hv : mvfderiv (Compact.latitudeModel p) euclideanPolar a v = 0) : v = 0 := by
  rw [euclideanPolar_mvfderiv] at hv
  have hu : inner ℝ (a.2 : Cartesian.AngularAmbient p) (a.2 : Cartesian.AngularAmbient p) = 1 := by
    rw [real_inner_self_eq_norm_sq,Cartesian.unitSphere_norm,one_pow]
  have hr := congrArg (fun x : Cartesian.AngularAmbient p => inner ℝ (a.2 : Cartesian.AngularAmbient p) x) hv
  simp only [inner_add_right,real_inner_smul_right,Compact.angularTangent_inner_radial,
    hu,mul_zero,mul_one,zero_add,inner_zero_right] at hr
  have hs : Cartesian.sphereInclusionTangent a.2 v.2 = 0 := by
    rw [hr,zero_smul,add_zero] at hv
    exact (smul_eq_zero.mp hv).resolve_left ha.ne'
  have hV : v.2 = 0 := by
    apply injective_mvfderiv_subtypeVal_sphere a.2
    exact hs.trans (map_zero _).symm
  exact Prod.ext hr hV

 theorem euclideanPolar_mvfderiv_surjective {p : ℕ} (a : Compact.LatitudeDomain p) (ha : 0 < a.1) :
    Function.Surjective (mvfderiv (Compact.latitudeModel p) euclideanPolar a) := by
  have hi : Function.Injective (mvfderiv (Compact.latitudeModel p) euclideanPolar a) := by
    intro v w he
    apply sub_eq_zero.mp
    apply euclideanPolar_mvfderiv_kernel a ha
    rw [map_sub,he,sub_self]
  have hd : Module.finrank ℝ (TangentSpace (Compact.latitudeModel p) a) =
      Module.finrank ℝ (Cartesian.AngularAmbient p) := by
    rw [(tangentSpaceCastModel (Compact.latitudeModel p) a).toLinearEquiv.finrank_eq]
    simp [Compact.latitudeModel,Nat.add_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi

 theorem euclideanPolar_covers {p : ℕ} (x : Cartesian.AngularAmbient p) (hx : x ≠ 0) :
    ∃ a : Compact.LatitudeDomain p, 0 < a.1 ∧ euclideanPolar a = x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Cartesian.RoundSphere p := ⟨‖x‖⁻¹ • x,by
    simp only [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']⟩
  refine ⟨(‖x‖,u),hn,?_⟩
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]

#print axioms euclideanPolar_mvfderiv
#print axioms euclideanPolar_mvfderiv_surjective
#print axioms euclideanPolar_covers

end
end RicciVerification.Pointed
