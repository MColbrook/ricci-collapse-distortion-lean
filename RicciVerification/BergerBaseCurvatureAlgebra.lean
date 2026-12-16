module

public import RicciVerification.BergerTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Rank-one Ricci contraction for a varying Berger metric

This module computes the trace of the curvature obtained by perturbing
an actual round product connection. The geometric application must
establish the connection and its derivative; no Ricci formula is assumed.
Rank-one traces and trace cyclicity are reused from pinned Mathlib.
-/

@[expose] public section

namespace RicciVerification.BergerBaseCurvature
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def pair (u : E) : E →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
@[simp] theorem pair_apply (u v : E) : pair u v = inner ℝ u v := rfl

def H (R V u v : E) : ℝ :=
  inner ℝ u v - inner ℝ R u * inner ℝ R v - inner ℝ V u * inner ℝ V v

def Q (R V : E) : E →ₗ[ℝ] E :=
  LinearMap.id - (pair R).smulRight R - (pair V).smulRight V

def S (R V : E) (h k : ℝ) : E →ₗ[ℝ] E := h • Q R V + k • (pair V).smulRight V

def K (R V : E) (L M : ℝ) (u : E) : E →ₗ[ℝ] ℝ :=
  L • pair u - (L * inner ℝ R u) • pair R + ((M - L) * inner ℝ V u) • pair V

@[simp] theorem K_apply (R V : E) (L M : ℝ) (u v : E) :
    K R V L M u v = L * H R V u v + M * inner ℝ V u * inner ℝ V v := by
  simp [K, H]
  ring

def D (R V : E) (J : E →ₗ[ℝ] E) (h k L M c : ℝ) (u : E) : E →ₗ[ℝ] E :=
  inner ℝ R u • S R V h k + (pair R).smulRight (S R V h k u) -
    (K R V L M u).smulRight R +
    c • ((pair V).smulRight (J u) + inner ℝ V u • J)

/-- `Y ↦ (∇_X Phi)(Y)` for the actual round product identity. -/
def phiLast (R V u : E) : E →ₗ[ℝ] E :=
  (pair V).smulRight (u - inner ℝ R u • R) -
    (pair u - inner ℝ R u • pair R).smulRight V

/-- `X ↦ (∇_X Phi)(Y)` for a fixed `Y`. -/
def phiFirst (R V v : E) : E →ₗ[ℝ] E :=
  inner ℝ V v • (LinearMap.id - (pair R).smulRight R) -
    (pair v - inner ℝ R v • pair R).smulRight V

def shapeFirst (R V : E) (J : E →ₗ[ℝ] E) (h k hp kp : ℝ) (v : E) : E →ₗ[ℝ] E :=
  hp • (pair R).smulRight (Q R V v) +
    (kp * inner ℝ V v) • (pair R).smulRight V +
    (k - h) • (((pair v).comp J).smulRight V + inner ℝ V v • J)

def shapeLast (R V : E) (J : E →ₗ[ℝ] E) (h k hp kp : ℝ) (u : E) : E →ₗ[ℝ] E :=
  inner ℝ R u • (hp • Q R V + kp • (pair V).smulRight V) +
    (k - h) • ((pair (J u)).smulRight V + (pair V).smulRight (J u))

def secondFirst (R V : E) (J : E →ₗ[ℝ] E) (L M Lp Mp : ℝ) (u v : E) : E →ₗ[ℝ] ℝ :=
  (Lp * H R V u v + Mp * inner ℝ V u * inner ℝ V v) • pair R +
    (M - L) • (inner ℝ V v • (pair u).comp J + inner ℝ V u • (pair v).comp J)

def secondLast (R V : E) (J : E →ₗ[ℝ] E) (L M Lp Mp : ℝ) (u v : E) : E →ₗ[ℝ] ℝ :=
  inner ℝ R u • K R V Lp Mp v +
    (M - L) • (inner ℝ V v • pair (J u) + inner ℝ (J u) v • pair V)

/-- `W ↦ (∇_W D)(u,v)`. Parameters with suffix `p` are radial derivatives. -/
def derivativeFirst (R V : E) (J : E →ₗ[ℝ] E)
    (h k L M c hp kp Lp Mp cp : ℝ) (u v : E) : E →ₗ[ℝ] E :=
  inner ℝ R u • shapeFirst R V J h k hp kp v +
    inner ℝ R v • shapeFirst R V J h k hp kp u -
    (secondFirst R V J L M Lp Mp u v).smulRight R +
    cp • (pair R).smulRight (inner ℝ V v • J u + inner ℝ V u • J v) +
    c • (((pair v).comp J).smulRight (J u) + inner ℝ V v • phiFirst R V u +
      ((pair u).comp J).smulRight (J v) + inner ℝ V u • phiFirst R V v)

/-- `W ↦ (∇_u D)(W,v)`. -/
def derivativeSecond (R V : E) (J : E →ₗ[ℝ] E)
    (h k L M c hp kp Lp Mp cp : ℝ) (u v : E) : E →ₗ[ℝ] E :=
  (pair R).smulRight (shapeLast R V J h k hp kp u v) +
    inner ℝ R v • shapeLast R V J h k hp kp u -
    (secondLast R V J L M Lp Mp u v).smulRight R +
    (cp * inner ℝ R u) • (inner ℝ V v • J + (pair V).smulRight (J v)) +
    c • (inner ℝ (J u) v • J + inner ℝ V v • phiLast R V u +
      (pair (J u)).smulRight (J v) + (pair V).smulRight (phiLast R V u v))

def referenceEnd (R u v : E) : E →ₗ[ℝ] E :=
  (inner ℝ u v - inner ℝ R u * inner ℝ R v) •
      (LinearMap.id - (pair R).smulRight R) -
    (pair v - inner ℝ R v • pair R).smulRight (u - inner ℝ R u • R)

def curvatureEnd (R V : E) (J : E →ₗ[ℝ] E)
    (h k L M c hp kp Lp Mp cp : ℝ) (u v : E) : E →ₗ[ℝ] E :=
  referenceEnd R u v + derivativeFirst R V J h k L M c hp kp Lp Mp cp u v -
    derivativeSecond R V J h k L M c hp kp Lp Mp cp u v +
    D R V J h k L M c (D R V J h k L M c u v) -
    (D R V J h k L M c u).comp (D R V J h k L M c v)

@[simp] theorem D_apply (R V : E) (J : E →ₗ[ℝ] E) (h k L M c : ℝ) (u v : E) :
    D R V J h k L M c u v =
      inner ℝ R u • S R V h k v + inner ℝ R v • S R V h k u -
        K R V L M u v • R + c • (inner ℝ V v • J u + inner ℝ V u • J v) := by
  simp [D]

/-- The algebraic derivative of the shape endomorphism, for the actual
reference identities `∇R=0` and `∇V=J`. -/
def dS (R V : E) (J : E →ₗ[ℝ] E) (h k hp kp : ℝ) (x y : E) : E :=
  (inner ℝ R x * hp) • Q R V y + (inner ℝ R x * kp * inner ℝ V y) • V +
    (k - h) • (inner ℝ (J x) y • V + inner ℝ V y • J x)

def dK (R V : E) (J : E →ₗ[ℝ] E) (L M Lp Mp : ℝ) (x y z : E) : ℝ :=
  inner ℝ R x * (Lp * H R V y z + Mp * inner ℝ V y * inner ℝ V z) +
    (M - L) * (inner ℝ (J x) y * inner ℝ V z + inner ℝ V y * inner ℝ (J x) z)

/-- Algebraic covariant derivative expression; its geometric use must
supply the actual reference and scalar derivative proofs. -/
def dD (R V : E) (J : E →ₗ[ℝ] E)
    (h k L M c hp kp Lp Mp cp : ℝ) (x y z : E) : E :=
  inner ℝ R y • dS R V J h k hp kp x z +
    inner ℝ R z • dS R V J h k hp kp x y - dK R V J L M Lp Mp x y z • R +
    (cp * inner ℝ R x) • (inner ℝ V z • J y + inner ℝ V y • J z) +
    c • (inner ℝ (J x) z • J y + inner ℝ V z • phiLast R V x y +
      inner ℝ (J x) y • J z + inner ℝ V y • phiLast R V x z)

theorem derivativeFirst_apply (R V : E) (J : E →ₗ[ℝ] E)
    (h k L M c hp kp Lp Mp cp : ℝ) (u v w : E) :
    derivativeFirst R V J h k L M c hp kp Lp Mp cp u v w =
      dD R V J h k L M c hp kp Lp Mp cp w u v := by
  simp only [derivativeFirst, shapeFirst, secondFirst, phiFirst, phiLast,
    dD, dS, dK, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.id_apply, pair_apply]
  rw [real_inner_comm v (J w), real_inner_comm u (J w),
    real_inner_comm u w, real_inner_comm v w]
  module

theorem derivativeSecond_apply (R V : E) (J : E →ₗ[ℝ] E)
    (h k L M c hp kp Lp Mp cp : ℝ) (u v w : E) :
    derivativeSecond R V J h k L M c hp kp Lp Mp cp u v w =
      dD R V J h k L M c hp kp Lp Mp cp u w v := by
  simp only [derivativeSecond, shapeLast, secondLast, phiLast,
    dD, dS, dK, K_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.id_apply, pair_apply]
  have hH : H R V v w = H R V w v := by
    unfold H
    rw [real_inner_comm v w]
    ring
  rw [hH]
  module

theorem referenceEnd_apply (R u v w : E) :
    referenceEnd R u v w =
      (inner ℝ u v - inner ℝ R u * inner ℝ R v) • (w - inner ℝ R w • R) -
        (inner ℝ w v - inner ℝ R w * inner ℝ R v) • (u - inner ℝ R u • R) := by
  simp only [referenceEnd, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply, pair_apply]
  rw [real_inner_comm v w]
  module

private theorem norm_sq_of_inner (u : E) (hu : inner ℝ u u = 1) : ‖u‖ ^ 2 = 1 := by
  simpa only [real_inner_self_eq_norm_sq] using hu

private theorem comp_rank (T : E →ₗ[ℝ] E) (f : E →ₗ[ℝ] ℝ) (v : E) :
    T.comp (f.smulRight v) = f.smulRight (T v) := by ext w; simp
private theorem rank_comp (T : E →ₗ[ℝ] E) (f : E →ₗ[ℝ] ℝ) (v : E) :
    (f.smulRight v).comp T = (f.comp T).smulRight v := by ext w; rfl

section Hopf
variable (R V : E) (J : E →ₗ[ℝ] E)
  (hRR : inner ℝ R R = 1) (hVV : inner ℝ V V = 1) (hRV : inner ℝ R V = 0)
  (hJR : J R = 0) (hJV : J V = 0)
  (hJ : ∀ x y, inner ℝ (J x) y = -inner ℝ x (J y))
  (hJ2 : ∀ x, J (J x) = -x + inner ℝ R x • R + inner ℝ V x • V)

include hJ hJR in
theorem radial_J (u : E) : inner ℝ R (J u) = 0 := by
  have h := hJ R u
  rw [hJR] at h
  simpa using h.symm

include hJ hJV in
theorem vertical_J (u : E) : inner ℝ V (J u) = 0 := by
  have h := hJ V u
  rw [hJV] at h
  simpa using h.symm

include hRR hVV hRV in
theorem Q_radial (u : E) : inner ℝ R (Q R V u) = 0 := by
  simp [Q, inner_sub_right, inner_smul_right, hRR, hRV, norm_sq_of_inner R hRR]

include hRR hVV hRV in
theorem Q_vertical (u : E) : inner ℝ V (Q R V u) = 0 := by
  have hVR : inner ℝ V R = 0 := by rw [real_inner_comm]; exact hRV
  simp [Q, inner_sub_right, inner_smul_right, hVV, hVR, norm_sq_of_inner V hVV]

include hRR hVV hRV in
theorem S_radial (h k : ℝ) (u : E) : inner ℝ R (S R V h k u) = 0 := by
  simp only [S, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    inner_add_right, inner_smul_right, Q_radial R V hRR hVV hRV u, hRV, pair_apply]
  ring

include hRR hVV hRV in
theorem S_vertical (h k : ℝ) (u : E) : inner ℝ V (S R V h k u) = k * inner ℝ V u := by
  simp only [S, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    inner_add_right, inner_smul_right, Q_vertical R V hRR hVV hRV u, hVV, pair_apply]
  ring

include hRR hVV hRV in
theorem S_R (h k : ℝ) : S R V h k R = 0 := by
  have hVR : inner ℝ V R = 0 := by rw [real_inner_comm]; exact hRV
  simp [S, Q, hRR, hVR, norm_sq_of_inner R hRR]

include hRR hVV hRV in
theorem S_V (h k : ℝ) : S R V h k V = k • V := by
  simp [S, Q, hVV, hRV, norm_sq_of_inner V hVV]

include hRR hVV hRV in
theorem K_S (h k L M : ℝ) (u v : E) :
    K R V L M u (S R V h k v) =
      h * L * H R V u v + k * M * inner ℝ V u * inner ℝ V v := by
  simp only [K_apply, H, S, Q, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    pair_apply, inner_add_right, inner_sub_right, inner_smul_right,
    hRR, hVV, hRV, show inner ℝ V R = 0 by rw [real_inner_comm, hRV]]
  rw [real_inner_comm u R, real_inner_comm u V]
  ring

include hRR hVV hRV hJR hJ in
theorem D_radial (h k L M c : ℝ) (u v : E) :
    inner ℝ R (D R V J h k L M c u v) = -K R V L M u v := by
  simp [D, inner_add_right, inner_sub_right, inner_smul_right,
    S_radial R V hRR hVV hRV, radial_J R J hJR hJ, hRR, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]

include hRR hVV hRV hJ hJ2 in
theorem J_inner (u v : E) : inner ℝ (J u) (J v) = H R V u v := by
  rw [hJ u (J v), hJ2 v]
  simp only [inner_add_right, inner_neg_right, inner_smul_right, H]
  rw [real_inner_comm u R, real_inner_comm u V]
  ring

include hJ hJ2 hRR hVV in
theorem trace_J_sq :
    LinearMap.trace ℝ E (J.comp J) = -((Module.finrank ℝ E : ℝ) - 2) := by
  have hEq : J.comp J = -LinearMap.id + (pair R).smulRight R + (pair V).smulRight V := by
    ext x
    exact hJ2 x
  rw [hEq]
  simp [hRR, hVV, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
  ring

include hRR hVV hRV in
theorem trace_S (h k : ℝ) : LinearMap.trace ℝ E (S R V h k) =
    ((Module.finrank ℝ E : ℝ) - 2) * h + k := by
  simp [S, Q, hRR, hVV, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
  ring

include hRR hVV hRV hJR hJV hJ in
theorem trace_D (h k L M c : ℝ) (u : E) :
    LinearMap.trace ℝ E (D R V J h k L M c u) =
      (((Module.finrank ℝ E : ℝ) - 2) * h + k) * inner ℝ R u := by
  have hVR : inner ℝ V R = 0 := by rw [real_inner_comm]; exact hRV
  have htr := BergerTrace.trace_skew_eq_zero J hJ
  simp [D, trace_S R V hRR hVV hRV, S_radial R V hRR hVV hRV,
    K, hVR, hRR, htr, vertical_J V J hJV hJ, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
  rw [real_inner_comm u R]
  ring


include hRR hVV hRV hJR hJV hJ in
theorem S_J (h k : ℝ) (u : E) : S R V h k (J u) = h • J u := by
  simp [S, Q, radial_J R J hJR hJ, vertical_J V J hJV hJ]

include hRR hVV hRV hJR hJV hJ in
theorem trace_S_J (h k : ℝ) :
    LinearMap.trace ℝ E ((S R V h k).comp J) = 0 := by
  have hEq : (S R V h k).comp J = h • J := by
    ext x
    exact S_J R V J hRR hVV hRV hJR hJV hJ h k x
  rw [hEq]
  simp [BergerTrace.trace_skew_eq_zero J hJ]

include hRR hVV hRV in
theorem S_formula (h k : ℝ) (u : E) :
    S R V h k u = h • u - (h * inner ℝ R u) • R +
      ((k - h) * inner ℝ V u) • V := by
  simp only [S, Q, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, pair_apply]
  module

include hRR hVV hRV in
theorem trace_S_sq (h k : ℝ) :
    LinearMap.trace ℝ E ((S R V h k).comp (S R V h k)) =
      ((Module.finrank ℝ E : ℝ) - 2) * h ^ 2 + k ^ 2 := by
  have hEq : (S R V h k).comp (S R V h k) =
      (h ^ 2) • Q R V + (k ^ 2) • (pair V).smulRight V := by
    ext x
    change S R V h k (S R V h k x) = _
    rw [S_formula R V hRR hVV hRV, S_radial R V hRR hVV hRV,
      S_vertical R V hRR hVV hRV, S_formula R V hRR hVV hRV]
    simp only [Q, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, pair_apply]
    module
  rw [hEq]
  simp [Q, hRR, hVV, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
  ring

include hRR hVV hRV hJR hJV hJ hJ2 in
theorem trace_D_comp (h k L M c : ℝ) (u v : E) :
    LinearMap.trace ℝ E ((D R V J h k L M c u).comp (D R V J h k L M c v)) =
      (((Module.finrank ℝ E : ℝ) - 2) * h ^ 2 + k ^ 2) *
          inner ℝ R u * inner ℝ R v -
        2 * (h * L * H R V u v + k * M * inner ℝ V u * inner ℝ V v) -
        (((Module.finrank ℝ E : ℝ) - 2) * c ^ 2) * inner ℝ V u * inner ℝ V v := by
  have hVR : inner ℝ V R = 0 := by rw [real_inner_comm]; exact hRV
  have htr := BergerTrace.trace_skew_eq_zero J hJ
  have hSJ := trace_S_J R V J hRR hVV hRV hJR hJV hJ h k
  have hJS : LinearMap.trace ℝ E (J.comp (S R V h k)) = 0 := by
    rw [LinearMap.trace_comp_comm', hSJ]
  have hKR (w : E) : K R V L M w R = 0 := by
    simp [K, hRR, hVR, norm_sq_of_inner R hRR]
    rw [real_inner_comm w R]
    ring
  have hH : H R V v u = H R V u v := by
    unfold H
    rw [real_inner_comm v u]
    ring
  simp only [D, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_sub,
    LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    comp_rank, rank_comp, map_add, map_sub, map_smul,
    LinearMap.trace_smulRight, LinearMap.comp_apply, pair_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    inner_add_right, inner_sub_right, inner_smul_right,
    S_R R V hRR hVV hRV, S_radial R V hRR hVV hRV,
    S_vertical R V hRR hVV hRV, radial_J R J hJR hJ,
    vertical_J V J hJV hJ, S_J R V J hRR hVV hRV hJR hJV hJ,
    trace_S_sq R V hRR hVV hRV, trace_J_sq R V J hRR hVV hJ hJ2,
    hSJ, hJS, hJR, hJV, htr, hRR, hRV, hVR, hVV, hKR, hH,
    K_S R V hRR hVV hRV, map_zero, inner_zero_right,
    zero_mul, mul_zero, zero_smul, zero_add, add_zero, sub_zero, smul_eq_mul]
  ring

include hRR hVV hRV in
theorem trace_referenceEnd (u v : E) :
    LinearMap.trace ℝ E (referenceEnd R u v) =
      ((Module.finrank ℝ E : ℝ) - 2) * (H R V u v + inner ℝ V u * inner ℝ V v) := by
  simp [referenceEnd, H, inner_sub_right, inner_smul_right, hRR, norm_sq_of_inner R hRR]
  rw [real_inner_comm v u, real_inner_comm v R]
  ring


include hRR hVV hRV in
theorem trace_phiFirst (u : E) :
    LinearMap.trace ℝ E (phiFirst R V u) =
      ((Module.finrank ℝ E : ℝ) - 2) * inner ℝ V u := by
  have hVR : inner ℝ V R = 0 := by rw [real_inner_comm]; exact hRV
  simp [phiFirst, hRR, hRV, hVR, norm_sq_of_inner R hRR]
  rw [real_inner_comm u V]
  ring

include hRR hVV hRV in
theorem trace_phiLast (u : E) : LinearMap.trace ℝ E (phiLast R V u) = 0 := by
  have hVR : inner ℝ V R = 0 := by rw [real_inner_comm]; exact hRV
  simp [phiLast, inner_sub_right, inner_smul_right, hRV, hVR]
  rw [real_inner_comm u V]
  ring

include hRR hVV hRV in
theorem vertical_phiLast (u v : E) :
    inner ℝ V (phiLast R V u v) = -H R V u v := by
  have hVR : inner ℝ V R = 0 := by rw [real_inner_comm]; exact hRV
  simp [phiLast, H, inner_sub_right, inner_smul_right, hVV, hVR, norm_sq_of_inner V hVV]
  ring

include hRR hVV hRV hJR hJV hJ hJ2 in
theorem trace_derivativeFirst (h k L M c hp kp Lp Mp cp : ℝ) (u v : E) :
    LinearMap.trace ℝ E (derivativeFirst R V J h k L M c hp kp Lp Mp cp u v) =
      -Lp * H R V u v - Mp * inner ℝ V u * inner ℝ V v +
        c * (-2 * H R V u v + 2 * ((Module.finrank ℝ E : ℝ) - 2) *
          inner ℝ V u * inner ℝ V v) := by
  have htr := BergerTrace.trace_skew_eq_zero J hJ
  have hSF (w : E) : LinearMap.trace ℝ E (shapeFirst R V J h k hp kp w) = 0 := by
    simp [shapeFirst, Q_radial R V hRR hVV hRV, hRV, hJV, htr, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
  have huv : inner ℝ v (J (J u)) = -H R V u v := by
    rw [hJ2 u]
    simp only [inner_add_right, inner_neg_right, inner_smul_right, H]
    rw [real_inner_comm v u, real_inner_comm v R, real_inner_comm v V]
    ring
  have hvu : inner ℝ u (J (J v)) = -H R V u v := by
    rw [hJ2 v]
    simp only [inner_add_right, inner_neg_right, inner_smul_right, H]
    rw [real_inner_comm u R, real_inner_comm u V]
    ring
  simp [derivativeFirst, hSF, secondFirst, hJR, hRR,
    inner_add_right, inner_smul_right, radial_J R J hJR hJ,
    trace_phiFirst R V hRR hVV hRV, huv, hvu, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
  ring

include hRR hVV hRV hJR hJV hJ hJ2 in
theorem trace_derivativeSecond (h k L M c hp kp Lp Mp cp : ℝ) (u v : E) :
    LinearMap.trace ℝ E (derivativeSecond R V J h k L M c hp kp Lp Mp cp u v) =
      (((Module.finrank ℝ E : ℝ) - 2) * hp + kp) * inner ℝ R u * inner ℝ R v := by
  have hVR : inner ℝ V R = 0 := by rw [real_inner_comm]; exact hRV
  have htr := BergerTrace.trace_skew_eq_zero J hJ
  have hPR (w : E) : inner ℝ (J w) R = 0 := by
    rw [real_inner_comm, radial_J R J hJR hJ]
  have hPV (w : E) : inner ℝ (J w) V = 0 := by
    rw [real_inner_comm, vertical_J V J hJV hJ]
  have hSL : LinearMap.trace ℝ E (shapeLast R V J h k hp kp u) =
      inner ℝ R u * (((Module.finrank ℝ E : ℝ) - 2) * hp + kp) := by
    simp [shapeLast, Q, hRR, hVV, hPV, vertical_J V J hJV hJ, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
    ring
  have hSLR : inner ℝ R (shapeLast R V J h k hp kp u v) = 0 := by
    simp [shapeLast, Q_radial R V hRR hVV hRV, hRV, radial_J R J hJR hJ,
      inner_add_right, inner_smul_right, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
  have hK : K R V Lp Mp v R = 0 := by
    simp [K, hRR, hVR, norm_sq_of_inner R hRR]
    rw [real_inner_comm v R]
    ring
  simp [derivativeSecond, hSL, hSLR, secondLast, hK, hPR,
    hVR, htr, vertical_J V J hJV hJ, trace_phiLast R V hRR hVV hRV,
    J_inner R V J hRR hVV hRV hJ hJ2,
    vertical_phiLast R V hRR hVV hRV, norm_sq_of_inner R hRR, norm_sq_of_inner V hVV]
  ring

include hRR hVV hRV hJR hJV hJ hJ2 in
/-- The Ricci trace of the displayed actual connection transformation.
The geometric application must identify its actual curvature endomorphism
with `curvatureEnd`; this algebra theorem introduces no geometric axiom. -/
theorem trace_curvatureEnd (h k L M c hp kp Lp Mp cp : ℝ) (u v : E) :
    LinearMap.trace ℝ E (curvatureEnd R V J h k L M c hp kp Lp Mp cp u v) =
      (-((Module.finrank ℝ E : ℝ) - 2) * (hp + h ^ 2) - kp - k ^ 2) *
          inner ℝ R u * inner ℝ R v +
      (((Module.finrank ℝ E : ℝ) - 2) - 2 * c - Lp -
        (((Module.finrank ℝ E : ℝ) - 4) * h + k) * L) * H R V u v +
      (((Module.finrank ℝ E : ℝ) - 2) * (1 + c) ^ 2 - Mp -
        (((Module.finrank ℝ E : ℝ) - 2) * h - k) * M) * inner ℝ V u * inner ℝ V v := by
  simp only [curvatureEnd, map_add, map_sub,
    trace_referenceEnd R V hRR hVV hRV,
    trace_derivativeFirst R V J hRR hVV hRV hJR hJV hJ hJ2,
    trace_derivativeSecond R V J hRR hVV hRV hJR hJV hJ hJ2,
    trace_D R V J hRR hVV hRV hJR hJV hJ,
    D_radial R V J hRR hVV hRV hJR hJ, K_apply,
    trace_D_comp R V J hRR hVV hRV hJR hJV hJ hJ2]
  ring

end Hopf
end
end RicciVerification.BergerBaseCurvature
