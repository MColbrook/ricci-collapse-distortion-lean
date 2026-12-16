module

public import RicciVerification.HopfRoundConnection

/-! The actual canonical round derivative of the native Hopf endomorphism. -/

@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Hopf
noncomputable section
attribute [local instance] Compact.hopfDimension

theorem contMDiff_eta_field {m : ℕ} {Y : (z : Sphere m) → TangentSpace (model m) z}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun z : Sphere m => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m)))) :
    ContMDiff (model m) 𝓘(ℝ, ℝ) ∞ (fun z : Sphere m => eta z (Y z)) := by
  have hpush := TauCeti.contMDiff_tangentBundle_sphere_iff.mp hY
  change ContMDiff (model m) 𝓘(ℝ, Ambient m) ∞ (fun z : Sphere m => inclusionTangent z (Y z)) at hpush
  have hZ : ContMDiff (model m) 𝓘(ℝ, Ambient m) ∞ (Subtype.val : Sphere m → Ambient m) :=
    contMDiff_coe_sphere
  have hI : ContDiff ℝ ∞ (fun v : Ambient m => Complex.I • v) :=
    ContDiff.const_smul Complex.I contDiff_id
  have hinner : ContDiff ℝ ∞ (fun v : Ambient m × Ambient m => inner ℝ v.1 v.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  convert! hinner.contMDiff.comp ((hI.contMDiff.comp hZ).prodMk_space hpush) using 1

/-- `(∇_u Phi)(Y)=eta(Y)u-round(u,Y)Xi`, for the actual canonical round LC. -/
theorem roundConnection_Phi {m : ℕ} {Y : (z : Sphere m) → TangentSpace (model m) z}
    (hY : ContMDiff (model m) (model m).tangent ∞
      (fun z : Sphere m => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))))
    (z : Sphere m) (u : TangentSpace (model m) z) :
    roundConnection m (fun y => Phi y (Y y)) z u =
      Phi z (roundConnection m Y z u) + eta z (Y z) • u - roundForm z u (Y z) • Xi z := by
  have hy := hY.mdifferentiableAt (x := z) (by simp)
  have hphi := (contMDiff_Phi_field hY).mdifferentiableAt (x := z) (by simp)
  have hι : MDifferentiableAt (model m) 𝓘(ℝ, Ambient m)
      (Subtype.val : Sphere m → Ambient m) z :=
    (contMDiff_coe_sphere (n := 2 * m + 1) (m := 1) z).mdifferentiableAt one_ne_zero
  have hpushSmooth := TauCeti.contMDiff_tangentBundle_sphere_iff.mp hY
  change ContMDiff (model m) 𝓘(ℝ, Ambient m) ∞
    (fun y : Sphere m => inclusionTangent y (Y y)) at hpushSmooth
  have hpush := hpushSmooth.mdifferentiableAt (x := z) (by simp)
  have hI : ContDiff ℝ ∞ (fun v : Ambient m => Complex.I • v) :=
    ContDiff.const_smul Complex.I contDiff_id
  have hIY : MDifferentiableAt (model m) 𝓘(ℝ, Ambient m)
      (fun y : Sphere m => Complex.I • inclusionTangent y (Y y)) z := by
    convert! (hI.contMDiff.comp hpushSmooth).mdifferentiableAt (x := z) (by simp) using 1
  have hη := (contMDiff_eta_field hY).mdifferentiableAt (x := z) (by simp)
  have hηZ : MDifferentiableAt (model m) 𝓘(ℝ, Ambient m)
      (fun y : Sphere m => eta y (Y y) • (y : Ambient m)) z := by
    convert! hη.smul hι using 1
  have hfun : (fun y : Sphere m => inclusionTangent y (Phi y (Y y))) =
      (fun y : Sphere m => Complex.I • inclusionTangent y (Y y) + eta y (Y y) • (y : Ambient m)) :=
    funext (fun y => Phi_inclusion y (Y y))
  have hDY : mvfderiv (model m) (fun y : Sphere m => inclusionTangent y (Y y)) z u =
      inclusionTangent z (roundConnection m Y z u) - roundForm z u (Y z) • (z : Ambient m) := by
    rw [roundConnection_inclusion hy]
    module
  apply injective_mvfderiv_subtypeVal_sphere (n := 2 * m + 1) z
  change inclusionTangent z (roundConnection m (fun y => Phi y (Y y)) z u) =
    inclusionTangent z (Phi z (roundConnection m Y z u) + eta z (Y z) • u - roundForm z u (Y z) • Xi z)
  rw [roundConnection_inclusion hphi, map_sub, map_add, map_smul, map_smul,
    Phi_inclusion, Xi_inclusion, hfun, mvfderiv_fun_add hIY hηZ,
    TauCeti.mvfderiv_const_smul hpush Complex.I, mvfderiv_fun_smul hη hι]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [roundConnection_eta_deriv hy, hDY, Phi_skew]
  simp only [smul_sub]
  rw [smul_comm Complex.I (roundForm z u (Y z))]
  have hιu : mvfderiv (model m) (Subtype.val : Sphere m → Ambient m) z u =
      inclusionTangent z u := rfl
  rw [hιu]
  module

#print axioms contMDiff_eta_field
#print axioms roundConnection_Phi

end
end RicciVerification.Hopf
