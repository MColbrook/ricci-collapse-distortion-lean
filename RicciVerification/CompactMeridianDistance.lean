module

public import RicciVerification.CompactHeightBound
public import RicciVerification.CompactDistance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import TauCeti.Geometry.Manifold.Riemannian.Distance

/-! The source lower meridian distance estimate for the actual compact
Riemannian path metric. Smooth inverse-cosine approximations have
differential norm at most one, uniformly up to the two poles. -/
@[expose] public section
open Bundle TauCeti.Manifold Filter
open scoped BigOperators ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

def height {p m : ℕ} (q : Manifold p m) : ℝ := (q.1 : PoleAmbient p) 0

 theorem height_contMDiff (p m : ℕ) :
    ContMDiff (model p m) 𝓘(ℝ, ℝ) ∞ (@height p m) :=
  (firstCoordinate p m 0).contDiff.contMDiff.comp (inclusion_contMDiff p m)

 theorem height_mvfderiv {p m : ℕ} (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    mvfderiv (model p m) height q u = (mvfderiv (model p m) inclusion q u).1 0 := by
  exact (firstCoordinate p m 0).mvfderiv_comp_apply
    ((inclusion_contMDiff p m).mdifferentiableAt (x := q) (by simp)) u

 theorem height_abs_le_one {p m : ℕ} (q : Manifold p m) : |height q| ≤ 1 :=
  abs_le.mpr (pole_height_bounds q.1)

 theorem approxHeight_abs_lt_one {p m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (q : Manifold p m) : |c * height q| < 1 := by
  rw [abs_mul, abs_of_nonneg hc0]
  calc
    c * |height q| ≤ c * 1 := mul_le_mul_of_nonneg_left (height_abs_le_one q) hc0
    _ < 1 := by simpa using hc1

 def approximateMeridian {p m : ℕ} (S c : ℝ) (q : Manifold p m) : ℝ :=
  S * Real.arccos (c * height q)

 theorem approximateMeridian_contMDiff (p m : ℕ) (S : ℝ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ContMDiff (model p m) 𝓘(ℝ, ℝ) ∞ (@approximateMeridian p m S c) := by
  intro q
  have hb := abs_lt.mp (approxHeight_abs_lt_one hc0 hc1 q)
  have harg : ContMDiffAt (model p m) 𝓘(ℝ, ℝ) ∞
      (fun x : Manifold p m => c * height x) q :=
    contMDiffAt_const.mul ((height_contMDiff p m).contMDiffAt (x := q))
  have harccos : ContDiffAt ℝ ∞ Real.arccos (c * height q) := Real.contDiffAt_arccos hb.1.ne' hb.2.ne
  exact contMDiffAt_const.mul (harccos.comp_contMDiffAt (I := model p m)
    (f := fun x : Manifold p m => c * height x) (x := q) harg)

 theorem approximateMeridian_mvfderiv {p m : ℕ} (S : ℝ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    mvfderiv (model p m) (approximateMeridian S c) q u =
      (S * (-(1 / Real.sqrt (1 - (c * height q) ^ 2)) * c)) *
        (mvfderiv (model p m) inclusion q u).1 0 := by
  have hb := abs_lt.mp (approxHeight_abs_lt_one hc0 hc1 q)
  have houter := ((Real.hasDerivAt_arccos hb.1.ne' hb.2.ne).comp (height q)
    ((hasDerivAt_id (height q)).const_mul c)).const_mul S
  have hchain := TauCeti.mvfderiv_comp_apply_of_differentiableAt houter.differentiableAt
    ((height_contMDiff p m).mdifferentiableAt (x := q) (by simp)) u
  rw [houter.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    height_mvfderiv] at hchain
  convert! hchain using 1 <;> simp only [smul_eq_mul, mul_one, mul_comm]

 theorem approximateMeridian_differential_sq_le {p m : ℕ} {S c : ℝ}
    (hS : 0 < S) (hc0 : 0 ≤ c) (hc1 : c < 1) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    (mvfderiv (model p m) (approximateMeridian S c) q u) ^ 2 ≤
      (riemannianMetric p m S hS).inner q u u := by
  let h : ℝ := height q
  let dh : ℝ := (mvfderiv (model p m) inclusion q u).1 0
  let g : ℝ := (riemannianMetric p m S hS).inner q u u
  have hmetric : 0 ≤ g := by
    by_cases hu : u = 0
    · simp [g, hu]
    · exact ((riemannianMetric p m S hS).pos q u hu).le
  have hb := abs_lt.mp (approxHeight_abs_lt_one hc0 hc1 q)
  have hden : 0 < 1 - (c * h) ^ 2 := by
    have hp : 0 < (1 - c * h) * (1 + c * h) :=
      mul_pos (by dsimp [h]; linarith [hb.2]) (by dsimp [h]; linarith [hb.1])
    nlinarith
  have hc : c ^ 2 ≤ 1 := by
    have hp : 0 ≤ (1 - c) * (1 + c) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hbound : S ^ 2 * dh ^ 2 ≤ (1 - h ^ 2) * g := height_dual_metric hS q u
  have hscaled := mul_le_mul_of_nonneg_left hbound (sq_nonneg c)
  have hcoeff : c ^ 2 * (1 - h ^ 2) ≤ 1 - (c * h) ^ 2 := by nlinarith
  have hfull : S ^ 2 * c ^ 2 * dh ^ 2 ≤ (1 - (c * h) ^ 2) * g := by
    calc
      _ = c ^ 2 * (S ^ 2 * dh ^ 2) := by ring
      _ ≤ c ^ 2 * ((1 - h ^ 2) * g) := hscaled
      _ = (c ^ 2 * (1 - h ^ 2)) * g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hmetric
  rw [approximateMeridian_mvfderiv S hc0 hc1]
  change (S * (-(1 / Real.sqrt (1 - (c * h) ^ 2)) * c) * dh) ^ 2 ≤ g
  calc
    _ = (S ^ 2 * c ^ 2 * dh ^ 2) / Real.sqrt (1 - (c * h) ^ 2) ^ 2 := by ring
    _ = (S ^ 2 * c ^ 2 * dh ^ 2) / (1 - (c * h) ^ 2) := by
      rw [Real.sq_sqrt hden.le]
    _ ≤ g := (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hfull)

#print axioms height_mvfderiv
#print axioms approximateMeridian_contMDiff
#print axioms approximateMeridian_mvfderiv
#print axioms approximateMeridian_differential_sq_le

end
end RicciVerification.Compact