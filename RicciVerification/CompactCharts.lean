module

public import RicciVerification.CompactMeridian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp

/-!
# Actual invertible meridian differentials away from the poles

No Ricci formula is postulated here. The sine-meridian differential is
proved injective directly in ambient coordinates, then invertible on the
genuine equal-dimensional tangent spaces of the sphere products.
-/

@[expose] public section

open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section

attribute [local instance] poleDimension hopfDimension angularDimension

theorem latitudeDerivative_kernel {p : ℕ} {S s t : ℝ}
    (hS : S ≠ 0) (hsin : Real.sin (θ S s) ≠ 0)
    (u v : Cartesian.AngularAmbient p)
    (h : latitudeDerivative S s u (t, v) = 0) : t = 0 ∧ v = 0 := by
  have hheight := congrArg (fun q : PoleAmbient p => q 0) h
  simp only [latitudeDerivative_apply, poleAssemble_zero, PiLp.zero_apply] at hheight
  have ht : t = 0 := by
    simpa [mul_eq_zero, hsin, hS] using hheight
  have htail : Real.sin (θ S s) • v = 0 := by
    ext i
    have hi := congrArg (fun q : PoleAmbient p => q i.succ) h
    simpa [latitudeDerivative_apply, ht, poleAssemble_succ] using hi
  exact ⟨ht, (smul_eq_zero.mp htail).resolve_left hsin⟩

theorem meridianAmbientMap_injective_mvfderiv {p m : ℕ} {S : ℝ} (hS : S ≠ 0)
    (a : MeridianDomain p m) (hsin : Real.sin (θ S a.1.1) ≠ 0) :
    Function.Injective (mvfderiv (meridianModel p m) (meridianAmbientMap S) a) := by
  have hker : ∀ v : TangentSpace (meridianModel p m) a,
      mvfderiv (meridianModel p m) (meridianAmbientMap S) a v = 0 → v = 0 := by
    intro v hv
    rw [meridianAmbientMap_mvfderiv] at hv
    have hlat := congrArg Prod.fst hv
    have hhopf := congrArg Prod.snd hv
    have htv := latitudeDerivative_kernel hS hsin
      (a.2 : Cartesian.AngularAmbient p) (Cartesian.sphereInclusionTangent a.2 v.2) hlat
    have hu : v.2 = 0 := by
      apply injective_mvfderiv_subtypeVal_sphere (n := p) a.2
      simpa [Cartesian.sphereInclusionTangent] using htv.2
    have hz : v.1.2 = 0 := by
      apply injective_mvfderiv_subtypeVal_sphere (n := 2 * m + 1) a.1.2
      simpa [hopfInclusionTangent] using hhopf
    exact Prod.ext (Prod.ext htv.1 hz) hu
  intro v w hvw
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hvw, sub_self]

theorem meridianAmbientMap_mvfderiv_comp {p m : ℕ} (S : ℝ) (a : MeridianDomain p m)
    (v : TangentSpace (meridianModel p m) a) :
    mvfderiv (meridianModel p m) (meridianAmbientMap S) a v =
      mvfderiv (model p m) inclusion (meridianSphereMap S a)
        (mfderiv (meridianModel p m) (model p m) (meridianSphereMap S) a v) := by
  have hdiff := (meridianSphereMap_contMDiff p m S).mdifferentiableAt (x := a) (by simp)
  have hinc := (inclusion_contMDiff p m).mdifferentiableAt
    (x := meridianSphereMap S a) (by simp)
  exact mvfderiv_comp_apply a hinc hdiff v

theorem meridianSphereMap_injective_mfderiv {p m : ℕ} {S : ℝ} (hS : S ≠ 0)
    (a : MeridianDomain p m) (hsin : Real.sin (θ S a.1.1) ≠ 0) :
    Function.Injective
      (mfderiv (meridianModel p m) (model p m) (meridianSphereMap S) a) := by
  intro v w hvw
  apply meridianAmbientMap_injective_mvfderiv hS a hsin
  rw [meridianAmbientMap_mvfderiv_comp, meridianAmbientMap_mvfderiv_comp, hvw]

theorem meridianSphereMap_isInvertible {p m : ℕ} {S : ℝ} (hS : S ≠ 0)
    (a : MeridianDomain p m) (hsin : Real.sin (θ S a.1.1) ≠ 0) :
    (mfderiv (meridianModel p m) (model p m) (meridianSphereMap S) a).IsInvertible := by
  let L := mfderiv (meridianModel p m) (model p m) (meridianSphereMap S) a
  have hinj : Function.Injective L := meridianSphereMap_injective_mfderiv hS a hsin
  have hdim : Module.finrank ℝ (TangentSpace (meridianModel p m) a) =
      Module.finrank ℝ (TangentSpace (model p m) (meridianSphereMap S a)) := by
    change Module.finrank ℝ ((ℝ × EuclideanSpace ℝ (Fin (2 * m + 1))) ×
        EuclideanSpace ℝ (Fin p)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (2 * m + 1)))
    simp
    omega
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

theorem meridian_sin_pos {S s : ℝ} (hS : 0 < S) (hs : s ∈ Set.Ioo 0 (Real.pi * S)) :
    0 < Real.sin (θ S s) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (inv_pos.mpr hS) hs.1
  · unfold θ
    calc
      S⁻¹ * s < S⁻¹ * (Real.pi * S) := mul_lt_mul_of_pos_left hs.2 (inv_pos.mpr hS)
      _ = Real.pi := by field_simp

theorem meridianSphereMap_isInvertible_on_source_interval {p m : ℕ} {S : ℝ}
    (hS : 0 < S) (a : MeridianDomain p m) (hs : a.1.1 ∈ Set.Ioo 0 (Real.pi * S)) :
    (mfderiv (meridianModel p m) (model p m) (meridianSphereMap S) a).IsInvertible :=
  meridianSphereMap_isInvertible hS.ne' a (meridian_sin_pos hS hs).ne'

/-- The latitude coordinates complementary to the height on the actual
ambient Euclidean sphere. -/
def poleTail (p : ℕ) : PoleAmbient p →L[ℝ] Cartesian.AngularAmbient p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2 (fun i => q i.succ)
      map_add' := by intro q r; ext i; rfl
      map_smul' := by intro c q; ext i; rfl }

@[simp] theorem poleTail_apply {p : ℕ} (q : PoleAmbient p) (i : Fin (p + 1)) :
    poleTail p q i = q i.succ := rfl

theorem poleAssemble_tail {p : ℕ} (q : PoleAmbient p) :
    poleAssemble p (q 0, poleTail p q) = q := by
  ext i
  exact Fin.cases (by rfl) (fun _ => by rfl) i

theorem pole_height_sq_add_tail_norm_sq {p : ℕ} (q : PoleSphere p) :
    ((q : PoleAmbient p) 0) ^ 2 + ‖poleTail p (q : PoleAmbient p)‖ ^ 2 = 1 := by
  have hnorm : ‖(q : PoleAmbient p)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.property
  have hsplit := poleAssemble_inner
    ((q : PoleAmbient p) 0, poleTail p (q : PoleAmbient p))
    ((q : PoleAmbient p) 0, poleTail p (q : PoleAmbient p))
  rw [poleAssemble_tail, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hnorm, one_pow] at hsplit
  nlinarith

theorem pole_height_bounds {p : ℕ} (q : PoleSphere p) :
    -1 ≤ (q : PoleAmbient p) 0 ∧ (q : PoleAmbient p) 0 ≤ 1 := by
  have h := pole_height_sq_add_tail_norm_sq q
  constructor <;> nlinarith [sq_nonneg ‖poleTail p (q : PoleAmbient p)‖]

/-- The actual two-pole complement, characterized by the height coordinate. -/
def AwayFromPoles {p m : ℕ} (q : Manifold p m) : Prop :=
  -1 < (q.1 : PoleAmbient p) 0 ∧ (q.1 : PoleAmbient p) 0 < 1

theorem meridianSphereMap_covers_awayFromPoles {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (q : Manifold p m) (hq : AwayFromPoles q) :
    ∃ a : MeridianDomain p m, a.1.1 ∈ Set.Ioo 0 (Real.pi * S) ∧
      meridianSphereMap S a = q := by
  let t := Real.arccos ((q.1 : PoleAmbient p) 0)
  have ht0 : 0 < t := Real.arccos_pos.mpr hq.2
  have htπ : t < Real.pi := Real.arccos_lt_pi.mpr hq.1
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hsplit := pole_height_sq_add_tail_norm_sq q.1
  have htail : ‖poleTail p (q.1 : PoleAmbient p)‖ = Real.sin t := by
    rw [Real.sin_arccos]
    have heq : 1 - ((q.1 : PoleAmbient p) 0) ^ 2 =
        ‖poleTail p (q.1 : PoleAmbient p)‖ ^ 2 := by nlinarith [hsplit]
    rw [heq, Real.sqrt_sq (norm_nonneg _)]
  let u : Cartesian.RoundSphere p :=
    ⟨(Real.sin t)⁻¹ • poleTail p (q.1 : PoleAmbient p), by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hsin.le), htail]
      exact inv_mul_cancel₀ hsin.ne'⟩
  have hθ : θ S (S * t) = t := by
    unfold θ
    rw [← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]
  refine ⟨((S * t, q.2), u), ⟨mul_pos hS ht0, ?_⟩, ?_⟩
  · nlinarith
  · apply Prod.ext
    · apply Subtype.ext
      change latitudeMap S (S * t, (u : Cartesian.AngularAmbient p)) = (q.1 : PoleAmbient p)
      rw [latitudeMap, hθ]
      have hcos : Real.cos t = (q.1 : PoleAmbient p) 0 :=
        Real.cos_arccos hq.1.le hq.2.le
      rw [hcos]
      change poleAssemble p ((q.1 : PoleAmbient p) 0,
        Real.sin t • ((Real.sin t)⁻¹ • poleTail p (q.1 : PoleAmbient p))) = _
      rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul, poleAssemble_tail]
    · rfl

#print axioms latitudeDerivative_kernel
#print axioms meridianSphereMap_isInvertible
#print axioms meridianSphereMap_isInvertible_on_source_interval
#print axioms meridianSphereMap_covers_awayFromPoles

end
end RicciVerification.Compact
