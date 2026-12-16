module

public import RicciVerification.CompactMetric
public import RicciVerification.PolarCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Source-coordinate identification of the actual compact metric

The Hopf one-form is identified with `Im ⟪z,dz⟫`, with unit circle
direction `i*z`. The latitude tensor will be identified through the actual
sine-meridian differential. No compact curvature or convergence assertion
is assumed here.
-/

@[expose] public section

open Bundle TauCeti.Manifold
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section

attribute [local instance] poleDimension hopfDimension

local instance angularDimension (p : ℕ) :
    Fact (Module.finrank ℝ (Cartesian.AngularAmbient p) = p + 1) := ⟨by simp⟩

/-- The source Hopf contact one-form, with its exact normalization. -/
theorem η_eq_im_complexInner {p m : ℕ} (q v : Ambient p m) :
    η q v = (inner ℂ q.2 v.2).im := by
  rw [η_apply, EuclideanSpace.real_inner_eq_re_inner, inner_smul_left]
  simp

theorem hopfCircle_inner_self {m : ℕ} (z : HopfSphere m) :
    inner ℝ (Complex.I • (z : HopfAmbient m)) (Complex.I • (z : HopfAmbient m)) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul]
  have hn : ‖(z : HopfAmbient m)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  rw [hn, one_pow]

theorem hopfCircle_perpendicular {m : ℕ} (z : HopfSphere m) :
    inner ℝ (z : HopfAmbient m) (Complex.I • (z : HopfAmbient m)) = 0 := by
  rw [EuclideanSpace.real_inner_eq_re_inner, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp

/-- The actual native tangent vector of the Hopf circle. -/
def hopfCircleTangent {m : ℕ} (z : HopfSphere m) : TangentSpace (𝓡 (2 * m + 1)) z :=
  TauCeti.sphereTangentProj z (Complex.I • (z : HopfAmbient m))

theorem hopfCircleTangent_inclusion {m : ℕ} (z : HopfSphere m) :
    mvfderiv (𝓡 (2 * m + 1)) (Subtype.val : HopfSphere m → HopfAmbient m) z
      (hopfCircleTangent z) = Complex.I • (z : HopfAmbient m) := by
  change mfderiv (𝓡 (2 * m + 1)) 𝓘(ℝ, HopfAmbient m) Subtype.val z
    (TauCeti.sphereTangentProj z (Complex.I • (z : HopfAmbient m))) = _
  rw [TauCeti.mfderiv_subtypeVal_sphereTangentProj, hopfCircle_perpendicular, zero_smul, sub_zero]

theorem horizontal_inner {p m : ℕ} (q : Manifold p m) (v w : Ambient p m) :
    inner ℝ (horizontal (inclusion q) v) (horizontal (inclusion q) w) =
      inner ℝ v.2 w.2 - η (inclusion q) v * η (inclusion q) w := by
  have hc := hopfCircle_inner_self q.2
  simp only [horizontal, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, η_apply, inclusion]
  rw [hc, real_inner_comm v.2 (Complex.I • (q.2 : HopfAmbient m))]
  ring

/-- The exact round-horizontal / circle splitting of the compact tensor. -/
theorem tensor_on_spheres {p m : ℕ} (S : ℝ) (q : Manifold p m) (v w : Ambient p m) :
    tensor S (inclusion q) v w =
      (S ^ 2 * D S (inclusion q)) * inner ℝ v.1 w.1 +
      (S ^ 4 * K S (inclusion q)) * (v.1 0 * w.1 0) +
      αSquared S (inclusion q) *
        (inner ℝ v.2 w.2 - η (inclusion q) v * η (inclusion q) w) +
      βSquared S (inclusion q) * (η (inclusion q) v * η (inclusion q) w) := by
  rw [tensor_decomposition, horizontal_inner]

theorem D_eq_inv_sqrt {p m : ℕ} (S : ℝ) (q : Ambient p m) :
    D S q = 1 / Real.sqrt (compactU S q) := by
  unfold D
  rw [neg_div, Real.rpow_neg (compactU_pos S q).le, ← Real.sqrt_eq_rpow, one_div]

/-- Exact rationalization of the latitude radial coefficient. -/
theorem D_add_latitudeSquared_mul_K {p m : ℕ} (S : ℝ) (q : Ambient p m) :
    D S q + K S q * latitudeSquared S q = 1 := by
  have hr := Real.sqrt_pos.2 (compactU_pos S q)
  have hs := Real.sq_sqrt (compactU_pos S q).le
  rw [D_eq_inv_sqrt]
  unfold K
  field_simp [hr.ne', show 1 + Real.sqrt (compactU S q) ≠ 0 by positivity]
  have hU : compactU S q = 1 + latitudeSquared S q := rfl
  nlinarith [hs, hU]

theorem model_finrank (p m : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + 1)) ×
      EuclideanSpace ℝ (Fin (2 * m + 1))) = p + 2 * m + 2 := by
  simp
  omega

theorem compactSpace_manifold (p m : ℕ) : CompactSpace (Manifold p m) := inferInstance

/-- Put the height coordinate before the Euclidean latitude coordinates. -/
def poleAssemble (p : ℕ) : (ℝ × Cartesian.AngularAmbient p) →L[ℝ] PoleAmbient p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (Fin.cons a.1 (fun i => a.2 i))
      map_add' := by
        intro a b
        ext i
        exact Fin.cases (by rfl) (fun _ => by rfl) i
      map_smul' := by
        intro c a
        ext i
        exact Fin.cases (by rfl) (fun _ => by rfl) i }

@[simp] theorem poleAssemble_zero {p : ℕ} (a : ℝ × Cartesian.AngularAmbient p) :
    poleAssemble p a 0 = a.1 := rfl

@[simp] theorem poleAssemble_succ {p : ℕ} (a : ℝ × Cartesian.AngularAmbient p) (i : Fin (p + 1)) :
    poleAssemble p a i.succ = a.2 i := rfl

theorem poleAssemble_inner {p : ℕ} (a b : ℝ × Cartesian.AngularAmbient p) :
    inner ℝ (poleAssemble p a) (poleAssemble p b) = a.1 * b.1 + inner ℝ a.2 b.2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]

def θ (S s : ℝ) : ℝ := S⁻¹ * s

/-- The actual ambient sine-meridian map. On unit directions this maps
into the standard unit sphere, whose meridian has physical scale `S`. -/
def latitudeMap {p : ℕ} (S : ℝ) (su : ℝ × Cartesian.AngularAmbient p) : PoleAmbient p :=
  poleAssemble p (Real.cos (θ S su.1), Real.sin (θ S su.1) • su.2)

def latitudeDerivative {p : ℕ} (S s : ℝ) (u : Cartesian.AngularAmbient p) :
    (ℝ × Cartesian.AngularAmbient p) →L[ℝ] PoleAmbient p :=
  (poleAssemble p).comp
    ((-Real.sin (θ S s) • (S⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Cartesian.AngularAmbient p))).prod
      (Real.sin (θ S s) • ContinuousLinearMap.snd ℝ ℝ (Cartesian.AngularAmbient p) +
        (Real.cos (θ S s) • (S⁻¹ •
          ContinuousLinearMap.fst ℝ ℝ (Cartesian.AngularAmbient p))).smulRight u))

@[simp] theorem latitudeDerivative_apply {p : ℕ} (S s t : ℝ)
    (u v : Cartesian.AngularAmbient p) :
    latitudeDerivative S s u (t, v) = poleAssemble p
      (-Real.sin (θ S s) * (S⁻¹ * t),
        Real.sin (θ S s) • v + (Real.cos (θ S s) * (S⁻¹ * t)) • u) := rfl

theorem latitudeMap_hasFDerivAt {p : ℕ} (S s : ℝ) (u : Cartesian.AngularAmbient p) :
    HasFDerivAt (latitudeMap S) (latitudeDerivative S s u) (s, u) := by
  have hfst : HasFDerivAt (fun x : ℝ × Cartesian.AngularAmbient p => x.1)
      (ContinuousLinearMap.fst ℝ ℝ (Cartesian.AngularAmbient p)) (s, u) := hasFDerivAt_fst
  have hθ : HasFDerivAt (fun x : ℝ × Cartesian.AngularAmbient p => θ S x.1)
      (S⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Cartesian.AngularAmbient p)) (s, u) := by
    simpa only [θ, Pi.smul_def, smul_eq_mul] using hfst.const_smul S⁻¹
  exact (poleAssemble p).hasFDerivAt.comp (s, u)
    (hθ.cos.prodMk (hθ.sin.smul hasFDerivAt_snd))

theorem latitudeMap_fderiv {p : ℕ} (S s : ℝ) (u : Cartesian.AngularAmbient p) :
    fderiv ℝ (latitudeMap S) (s, u) = latitudeDerivative S s u :=
  (latitudeMap_hasFDerivAt S s u).fderiv

theorem latitudeMap_contDiff (p : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@latitudeMap p S) := by
  have hθ : ContDiff ℝ ∞ (fun x : ℝ × Cartesian.AngularAmbient p => θ S x.1) := by
    unfold θ
    fun_prop
  exact (poleAssemble p).contDiff.comp (hθ.cos.prodMk (hθ.sin.smul contDiff_snd))

theorem latitudeMap_memSphere {p : ℕ} (S s : ℝ) (u : Cartesian.RoundSphere p) :
    latitudeMap S (s, (u : Cartesian.AngularAmbient p)) ∈
      Metric.sphere (0 : PoleAmbient p) 1 := by
  have hu : inner ℝ (u : Cartesian.AngularAmbient p) (u : Cartesian.AngularAmbient p) = 1 := by
    rw [real_inner_self_eq_norm_sq, Cartesian.unitSphere_norm, one_pow]
  have hinner : inner ℝ (latitudeMap S (s, (u : Cartesian.AngularAmbient p)))
      (latitudeMap S (s, (u : Cartesian.AngularAmbient p))) = 1 := by
    simp only [latitudeMap, poleAssemble_inner, real_inner_smul_left,
      real_inner_smul_right, hu]
    nlinarith [Real.sin_sq_add_cos_sq (θ S s)]
  simp only [Metric.mem_sphere, dist_zero_right]
  nlinarith [real_inner_self_eq_norm_sq
    (latitudeMap S (s, (u : Cartesian.AngularAmbient p))), norm_nonneg
      (latitudeMap S (s, (u : Cartesian.AngularAmbient p)))]

abbrev LatitudeDomain (p : ℕ) := ℝ × Cartesian.RoundSphere p
abbrev latitudeModel (p : ℕ) := 𝓘(ℝ, ℝ).prod (𝓡 p)

/-- The actual smooth sine-meridian map into the canonical round sphere. -/
def latitudeSphere {p : ℕ} (S : ℝ) (a : LatitudeDomain p) : PoleSphere p :=
  ⟨latitudeMap S (a.1, (a.2 : Cartesian.AngularAmbient p)),
    latitudeMap_memSphere S a.1 a.2⟩

theorem latitudeSphere_contMDiff (p : ℕ) (S : ℝ) :
    ContMDiff (latitudeModel p) (𝓡 (p + 1)) ∞ (@latitudeSphere p S) := by
  have hcoords : ContMDiff (latitudeModel p) 𝓘(ℝ, ℝ × Cartesian.AngularAmbient p) ∞
      (fun a : LatitudeDomain p => (a.1, (a.2 : Cartesian.AngularAmbient p))) :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  exact ((latitudeMap_contDiff p S).contMDiff.comp hcoords).codRestrict_sphere
    (fun a => latitudeMap_memSphere S a.1 a.2)

/-- The physical radius used by equation (5.1). -/
def meridianRadius (S s : ℝ) : ℝ := S * Real.sin (θ S s)

theorem latitudeSquared_latitudeMap {p m : ℕ} (S s : ℝ)
    (u : Cartesian.RoundSphere p) (z : HopfAmbient m) :
    latitudeSquared S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z) =
      meridianRadius S s ^ 2 := by
  have hu := Cartesian.unitSphere_coordinates_unit u
  change (∑ i : Fin (p + 1), ((u : Cartesian.AngularAmbient p) i) ^ 2) = 1 at hu
  simp only [latitudeSquared, firstCoordinate_apply, latitudeMap, poleAssemble_succ,
    PiLp.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, hu]
  simp [meridianRadius, mul_pow]

theorem compactU_latitudeMap {p m : ℕ} (S s : ℝ)
    (u : Cartesian.RoundSphere p) (z : HopfAmbient m) :
    compactU S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z) =
      paperU (meridianRadius S s) := by
  rw [compactU, latitudeSquared_latitudeMap]
  rfl

theorem compactL_latitudeMap {p m : ℕ} (S s : ℝ)
    (u : Cartesian.RoundSphere p) (z : HopfAmbient m) :
    compactL S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z) =
      paperL (meridianRadius S s) := by
  rw [compactL, compactU_latitudeMap]
  rfl

theorem A_latitudeMap {p m : ℕ} (S s : ℝ)
    (u : Cartesian.RoundSphere p) (z : HopfAmbient m) :
    A S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z) =
      paperA (meridianRadius S s) := by
  rw [A, compactL_latitudeMap]
  rfl

theorem B_latitudeMap {p m : ℕ} (S s : ℝ)
    (u : Cartesian.RoundSphere p) (z : HopfAmbient m) :
    B S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z) =
      paperB (meridianRadius S s) := by
  rw [B, compactU_latitudeMap, compactL_latitudeMap]
  rfl

theorem D_latitudeMap {p m : ℕ} (S s : ℝ)
    (u : Cartesian.RoundSphere p) (z : HopfAmbient m) :
    D S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z) =
      paperU (meridianRadius S s) ^ (-(1 : ℝ) / 2) := by
  rw [D, compactU_latitudeMap]

theorem latitudeDerivative_inner {p : ℕ} (S s t t' : ℝ)
    (u v w : Cartesian.AngularAmbient p)
    (hu : inner ℝ u u = 1) (hv : inner ℝ u v = 0) (hw : inner ℝ u w = 0) :
    inner ℝ (latitudeDerivative S s u (t, v)) (latitudeDerivative S s u (t', w)) =
      (S⁻¹) ^ 2 * (t * t') + Real.sin (θ S s) ^ 2 * inner ℝ v w := by
  have hv' : inner ℝ v u = 0 := by rw [real_inner_comm]; exact hv
  calc
    _ = (Real.sin (θ S s) ^ 2 + Real.cos (θ S s) ^ 2) *
        (S⁻¹) ^ 2 * (t * t') + Real.sin (θ S s) ^ 2 * inner ℝ v w := by
      simp only [latitudeDerivative_apply, poleAssemble_inner, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, hu, hv', hw]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

theorem latitudeDerivative_pole_pairing {p m : ℕ} {S : ℝ} (hS : S ≠ 0)
    (s t t' : ℝ) (u : Cartesian.RoundSphere p) (z : HopfAmbient m)
    (v w : Cartesian.AngularAmbient p)
    (hv : inner ℝ (u : Cartesian.AngularAmbient p) v = 0)
    (hw : inner ℝ (u : Cartesian.AngularAmbient p) w = 0) :
    (S ^ 2 * D S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z)) *
        inner ℝ (latitudeDerivative S s (u : Cartesian.AngularAmbient p) (t, v))
          (latitudeDerivative S s (u : Cartesian.AngularAmbient p) (t', w)) +
      (S ^ 4 * K S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z)) *
        (latitudeDerivative S s (u : Cartesian.AngularAmbient p) (t, v) 0 *
          latitudeDerivative S s (u : Cartesian.AngularAmbient p) (t', w) 0) =
      t * t' + paperF (meridianRadius S s) ^ 2 * inner ℝ v w := by
  have hu : inner ℝ (u : Cartesian.AngularAmbient p) (u : Cartesian.AngularAmbient p) = 1 := by
    rw [real_inner_self_eq_norm_sq, Cartesian.unitSphere_norm, one_pow]
  rw [latitudeDerivative_inner S s t t' _ v w hu hv hw]
  simp only [latitudeDerivative_apply, poleAssemble_zero]
  have hrad := D_add_latitudeSquared_mul_K S
    (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z)
  rw [latitudeSquared_latitudeMap] at hrad
  have hf := Cartesian.paperF_square (meridianRadius S s)
  rw [← D_latitudeMap S s u z] at hf
  have heq : (S ^ 2 * D S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z)) *
        ((S⁻¹) ^ 2 * (t * t') + Real.sin (θ S s) ^ 2 * inner ℝ v w) +
      (S ^ 4 * K S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z)) *
        (-Real.sin (θ S s) * (S⁻¹ * t) * (-Real.sin (θ S s) * (S⁻¹ * t'))) =
      (D S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z) +
          K S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z) *
            meridianRadius S s ^ 2) * (t * t') +
        (meridianRadius S s ^ 2 * D S (latitudeMap S (s, (u : Cartesian.AngularAmbient p)), z)) *
          inner ℝ v w := by
    unfold meridianRadius
    field_simp [hS]
    ring
  rw [heq, hrad, ← hf, one_mul]

#print axioms η_eq_im_complexInner
#print axioms hopfCircleTangent_inclusion
#print axioms tensor_on_spheres
#print axioms D_add_latitudeSquared_mul_K
#print axioms latitudeMap_hasFDerivAt
#print axioms latitudeSphere_contMDiff
#print axioms A_latitudeMap
#print axioms B_latitudeMap
#print axioms latitudeDerivative_pole_pairing

end
end RicciVerification.Compact
