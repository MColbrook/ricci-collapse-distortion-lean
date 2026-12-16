module

public import RicciVerification.MetricTensor
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual smooth compact metric construction

The compact tensor is defined globally in ambient coordinates before being
restricted to the canonical product of spheres. The coefficients depend on
the square of the latitude radius, so no nonsmooth norm or pole distance
enters this construction. The Hopf block uses the actual ambient circle
direction `i*z` and its orthogonal horizontal projection at unit points.

This file does not assume or assert the compact Ricci, distance comparison,
convergence, volume or Gromov--Hausdorff conclusions of Proposition 5.1.
-/

@[expose] public section

open scoped BigOperators ContDiff Manifold
open Bundle TauCeti.Manifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact

noncomputable section

abbrev PoleAmbient (p : ℕ) := EuclideanSpace ℝ (Fin (p + 2))
abbrev HopfAmbient (m : ℕ) := EuclideanSpace ℂ (Fin (m + 1))
abbrev Ambient (p m : ℕ) := PoleAmbient p × HopfAmbient m
abbrev PoleSphere (p : ℕ) := Metric.sphere (0 : PoleAmbient p) 1
abbrev HopfSphere (m : ℕ) := Metric.sphere (0 : HopfAmbient m) 1
abbrev Manifold (p m : ℕ) := PoleSphere p × HopfSphere m
abbrev model (p m : ℕ) := (𝓡 (p + 1)).prod (𝓡 (2 * m + 1))

def firstCoordinate (p m : ℕ) (i : Fin (p + 2)) : Ambient p m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (p + 2) => ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (PoleAmbient p) (HopfAmbient m)))

@[simp] theorem firstCoordinate_apply {p m : ℕ} (i : Fin (p + 2)) (q : Ambient p m) :
    firstCoordinate p m i q = q.1 i := rfl

def latitudeSquared {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ :=
  S ^ 2 * ∑ i : Fin (p + 1), (firstCoordinate p m i.succ q) ^ 2

def compactU {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ := 1 + latitudeSquared S q
def compactL {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ := 100 + Real.log (compactU S q)
def κ (S : ℝ) : ℝ := S ^ (-(1 : ℝ) / 2)
def D {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ := (compactU S q) ^ (-(1 : ℝ) / 2)
def K {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ :=
  1 / (Real.sqrt (compactU S q) * (1 + Real.sqrt (compactU S q)))
def A {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ := (compactL S q) ^ (-(1 : ℝ) / 8)
def B {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ :=
  (1 / 2 : ℝ) * ((compactU S q) ^ (-(1 : ℝ) / 2) *
    (compactL S q) ^ (-(3 : ℝ) / 4))
def αSquared {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ := (A S q) ^ 2 / κ S
def βSquared {p m : ℕ} (S : ℝ) (q : Ambient p m) : ℝ :=
  (B S q + κ S) ^ 2 / (4 * (κ S) ^ 2)

def poleRound (p m : ℕ) : Ambient p m →L[ℝ] Ambient p m →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ (PoleAmbient p) (HopfAmbient m))
    (ContinuousLinearMap.fst ℝ (PoleAmbient p) (HopfAmbient m))

def hopfRound (p m : ℕ) : Ambient p m →L[ℝ] Ambient p m →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ (PoleAmbient p) (HopfAmbient m))
    (ContinuousLinearMap.snd ℝ (PoleAmbient p) (HopfAmbient m))

/-- The actual Hopf connection covector in ambient coordinates. -/
def η {p m : ℕ} (q : Ambient p m) : Ambient p m →L[ℝ] ℝ :=
  (innerSL ℝ (Complex.I • q.2)).comp
    (ContinuousLinearMap.snd ℝ (PoleAmbient p) (HopfAmbient m))

@[simp] theorem η_apply {p m : ℕ} (q v : Ambient p m) :
    η q v = inner ℝ (Complex.I • q.2) v.2 := rfl

def horizontal {p m : ℕ} (q v : Ambient p m) : HopfAmbient m :=
  v.2 - η q v • (Complex.I • q.2)

/-- A positive ambient extension of the exact source compact tensor.
On the unit Hopf sphere the last two summands are the Berger metric. -/
def tensor {p m : ℕ} (S : ℝ) (q : Ambient p m) :
    Ambient p m →L[ℝ] Ambient p m →L[ℝ] ℝ :=
  (S ^ 2 * D S q) • poleRound p m +
    (S ^ 4 * K S q) • Cartesian.squareCovector (firstCoordinate p m 0) +
    αSquared S q • hopfRound p m +
    (αSquared S q * (inner ℝ (Complex.I • q.2) (Complex.I • q.2) - 2) + βSquared S q) •
      Cartesian.squareCovector (η q)

theorem tensor_apply {p m : ℕ} (S : ℝ) (q v w : Ambient p m) :
    tensor S q v w =
      (S ^ 2 * D S q) * inner ℝ v.1 w.1 +
      (S ^ 4 * K S q) * (v.1 0 * w.1 0) +
      αSquared S q * inner ℝ v.2 w.2 +
      (αSquared S q * (inner ℝ (Complex.I • q.2) (Complex.I • q.2) - 2) + βSquared S q) *
        (η q v * η q w) := by
  simp [tensor, poleRound, hopfRound, Cartesian.squareCovector_apply,
    ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]

theorem tensor_decomposition {p m : ℕ} (S : ℝ) (q v w : Ambient p m) :
    tensor S q v w =
      (S ^ 2 * D S q) * inner ℝ v.1 w.1 +
      (S ^ 4 * K S q) * (v.1 0 * w.1 0) +
      αSquared S q * inner ℝ (horizontal q v) (horizontal q w) +
      βSquared S q * (η q v * η q w) := by
  rw [tensor_apply]
  simp only [horizontal, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, η_apply]
  rw [real_inner_comm v.2 (Complex.I • q.2)]
  ring

theorem latitudeSquared_nonneg {p m : ℕ} (S : ℝ) (q : Ambient p m) :
    0 ≤ latitudeSquared S q := by
  exact mul_nonneg (sq_nonneg S) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem compactU_ge_one {p m : ℕ} (S : ℝ) (q : Ambient p m) : 1 ≤ compactU S q :=
  le_add_of_nonneg_right (latitudeSquared_nonneg S q)

theorem compactU_pos {p m : ℕ} (S : ℝ) (q : Ambient p m) : 0 < compactU S q :=
  zero_lt_one.trans_le (compactU_ge_one S q)

theorem compactL_pos {p m : ℕ} (S : ℝ) (q : Ambient p m) : 0 < compactL S q := by
  have hl := Real.log_nonneg (compactU_ge_one S q)
  unfold compactL
  linarith

theorem κ_pos {S : ℝ} (hS : 0 < S) : 0 < κ S := Real.rpow_pos_of_pos hS _
theorem D_pos {p m : ℕ} (S : ℝ) (q : Ambient p m) : 0 < D S q :=
  Real.rpow_pos_of_pos (compactU_pos S q) _
theorem K_pos {p m : ℕ} (S : ℝ) (q : Ambient p m) : 0 < K S q := by
  have hr := Real.sqrt_pos.2 (compactU_pos S q)
  unfold K
  positivity
theorem A_pos {p m : ℕ} (S : ℝ) (q : Ambient p m) : 0 < A S q :=
  Real.rpow_pos_of_pos (compactL_pos S q) _
theorem B_pos {p m : ℕ} (S : ℝ) (q : Ambient p m) : 0 < B S q := by
  unfold B
  exact mul_pos (by norm_num) (mul_pos (Real.rpow_pos_of_pos (compactU_pos S q) _)
    (Real.rpow_pos_of_pos (compactL_pos S q) _))
theorem αSquared_pos {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Ambient p m) :
    0 < αSquared S q := div_pos (pow_pos (A_pos S q) 2) (κ_pos hS)
theorem βSquared_pos {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Ambient p m) :
    0 < βSquared S q := by
  have hk := κ_pos hS
  exact div_pos (pow_pos (add_pos (B_pos S q) hk) 2) (by positivity)

theorem tensor_positive {p m : ℕ} {S : ℝ} (hS : 0 < S) (q v : Ambient p m)
    (hv : v ≠ 0) : 0 < tensor S q v v := by
  rw [tensor_decomposition]
  have hD : 0 < S ^ 2 * D S q := mul_pos (pow_pos hS 2) (D_pos S q)
  have hK : 0 ≤ S ^ 4 * K S q := mul_nonneg (by positivity) (K_pos S q).le
  have ha := αSquared_pos hS q
  have hb := βSquared_pos hS q
  have h1 : 0 ≤ inner ℝ v.1 v.1 := real_inner_self_nonneg
  have h2 : 0 ≤ inner ℝ (horizontal q v) (horizontal q v) := real_inner_self_nonneg
  have hnR := mul_nonneg hD.le h1
  have hnK := mul_nonneg hK (mul_self_nonneg (v.1 0))
  have hnH := mul_nonneg ha.le h2
  have hnZ := mul_nonneg hb.le (mul_self_nonneg (η q v))
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := fun h => hv (Prod.ext hv1 h)
    by_cases hη : η q v = 0
    · have hhor : horizontal q v = v.2 := by simp [horizontal, hη]
      have hh : 0 < αSquared S q * inner ℝ (horizontal q v) (horizontal q v) := by
        rw [hhor]
        exact mul_pos ha (real_inner_self_pos.mpr hv2)
      nlinarith
    · have hz := mul_pos hb (mul_self_pos.mpr hη)
      have hn := mul_nonneg ha.le h2
      have hk := mul_nonneg hK (mul_self_nonneg (v.1 0))
      nlinarith
  · have hh := real_inner_self_pos.mpr hv1
    have hn1 := mul_nonneg hK (mul_self_nonneg (v.1 0))
    have hn2 := mul_nonneg ha.le h2
    have hn3 := mul_nonneg hb.le (mul_self_nonneg (η q v))
    nlinarith

theorem tensor_symmetric {p m : ℕ} (S : ℝ) (q v w : Ambient p m) :
    tensor S q v w = tensor S q w v := by
  rw [tensor_apply, tensor_apply, real_inner_comm v.1 w.1, real_inner_comm v.2 w.2]
  ring

theorem latitudeSquared_contDiff (p m : ℕ) (S : ℝ) :
    ContDiff ℝ ∞ (@latitudeSquared p m S) := by
  unfold latitudeSquared
  fun_prop

theorem compactU_contDiff (p m : ℕ) (S : ℝ) :
    ContDiff ℝ ∞ (@compactU p m S) :=
  contDiff_const.add (latitudeSquared_contDiff p m S)

theorem compactL_contDiff (p m : ℕ) (S : ℝ) :
    ContDiff ℝ ∞ (@compactL p m S) :=
  contDiff_const.add ((compactU_contDiff p m S).log fun q => (compactU_pos S q).ne')

theorem D_contDiff (p m : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@D p m S) :=
  (compactU_contDiff p m S).rpow_const_of_ne fun q => (compactU_pos S q).ne'

theorem K_contDiff (p m : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@K p m S) := by
  have hs := (compactU_contDiff p m S).sqrt fun q => (compactU_pos S q).ne'
  exact contDiff_const.div (hs.mul (contDiff_const.add hs)) fun q => by
    have hr := Real.sqrt_pos.2 (compactU_pos S q)
    positivity

theorem A_contDiff (p m : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@A p m S) :=
  (compactL_contDiff p m S).rpow_const_of_ne fun q => (compactL_pos S q).ne'

theorem B_contDiff (p m : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@B p m S) :=
  contDiff_const.mul (((compactU_contDiff p m S).rpow_const_of_ne
    (fun q => (compactU_pos S q).ne')).mul
    ((compactL_contDiff p m S).rpow_const_of_ne fun q => (compactL_pos S q).ne'))

theorem αSquared_contDiff (p m : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@αSquared p m S) :=
  ((A_contDiff p m S).pow 2).div_const _

theorem βSquared_contDiff (p m : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@βSquared p m S) :=
  (((B_contDiff p m S).add contDiff_const).pow 2).div_const _

/-- Smoothness in all ambient spatial coordinates, including both poles.
Only squared latitude coordinates occur in the scalar coefficients. -/
theorem tensor_contDiff (p m : ℕ) (S : ℝ) : ContDiff ℝ ∞ (@tensor p m S) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [tensor_apply]
  have hD := D_contDiff p m S
  have hK := K_contDiff p m S
  have hα := αSquared_contDiff p m S
  have hβ := βSquared_contDiff p m S
  have hJ : ContDiff ℝ ∞ (fun q : Ambient p m => Complex.I • q.2) :=
    ContDiff.const_smul Complex.I contDiff_snd
  have hJJ : ContDiff ℝ ∞ (fun q : Ambient p m =>
      inner ℝ (Complex.I • q.2) (Complex.I • q.2)) := hJ.inner ℝ hJ
  have hηv : ContDiff ℝ ∞ (fun q : Ambient p m => η q v) :=
    hJ.inner ℝ contDiff_const
  have hηw : ContDiff ℝ ∞ (fun q : Ambient p m => η q w) :=
    hJ.inner ℝ contDiff_const
  fun_prop

theorem tensor_isCoercive {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Ambient p m) :
    IsCoercive (tensor S q) :=
  Cartesian.positive_isCoercive (tensor S q) (tensor_positive hS q)

/-- A genuine global smooth positive metric on the ambient product. Its
restriction to the product of unit spheres gives the compact construction. -/
def ambientMetric (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Ambient p m) ∞ (Ambient p m)
      (fun q : Ambient p m => TangentSpace 𝓘(ℝ, Ambient p m) q) :=
  Cartesian.metricFromCoercive (tensor S) (tensor_contDiff p m S)
    (tensor_symmetric S) (tensor_isCoercive hS)

theorem ambientMetric_inner {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Ambient p m)
    (v w : TangentSpace 𝓘(ℝ, Ambient p m) q) :
    (ambientMetric p m S hS).inner q v w = tensor S q
      (tangentSpaceCastModel 𝓘(ℝ, Ambient p m) q v)
      (tangentSpaceCastModel 𝓘(ℝ, Ambient p m) q w) := rfl

local instance poleDimension (p : ℕ) :
    Fact (Module.finrank ℝ (PoleAmbient p) = (p + 1) + 1) :=
  ⟨by simp [PoleAmbient]⟩

local instance hopfDimension (m : ℕ) :
    Fact (Module.finrank ℝ (HopfAmbient m) = (2 * m + 1) + 1) :=
  TauCeti.factFinrankEuclideanSpaceComplex m

/-- The actual inclusion of the canonical compact product of spheres. -/
def inclusion {p m : ℕ} (q : Manifold p m) : Ambient p m := (q.1, q.2)

theorem inclusion_contMDiff (p m : ℕ) :
    ContMDiff (model p m) 𝓘(ℝ, Ambient p m) ∞ (@inclusion p m) :=
  ((contMDiff_coe_sphere (n := p + 1)).comp contMDiff_fst).prodMk_space
    ((contMDiff_coe_sphere (n := 2 * m + 1)).comp contMDiff_snd)

theorem inclusion_mvfderiv {p m : ℕ} (q : Manifold p m)
    (v : TangentSpace (model p m) q) :
    mvfderiv (model p m) inclusion q v =
      (mvfderiv (𝓡 (p + 1)) (Subtype.val : PoleSphere p → PoleAmbient p) q.1 v.1,
        mvfderiv (𝓡 (2 * m + 1)) (Subtype.val : HopfSphere m → HopfAmbient m) q.2 v.2) := by
  have hP : MDifferentiableAt (𝓡 (p + 1)) 𝓘(ℝ, PoleAmbient p)
      (Subtype.val : PoleSphere p → PoleAmbient p) q.1 :=
    (contMDiff_coe_sphere (n := p + 1) (m := 1)).mdifferentiableAt one_ne_zero
  have hH : MDifferentiableAt (𝓡 (2 * m + 1)) 𝓘(ℝ, HopfAmbient m)
      (Subtype.val : HopfSphere m → HopfAmbient m) q.2 :=
    (contMDiff_coe_sphere (n := 2 * m + 1) (m := 1)).mdifferentiableAt one_ne_zero
  have hfst : MDifferentiableAt (model p m) (𝓡 (p + 1))
      (Prod.fst : Manifold p m → PoleSphere p) q := mdifferentiableAt_fst
  have hsnd : MDifferentiableAt (model p m) (𝓡 (2 * m + 1))
      (Prod.snd : Manifold p m → HopfSphere m) q := mdifferentiableAt_snd
  have hp : mvfderiv (model p m) inclusion q v =
      (mvfderiv (model p m) (fun q : Manifold p m => (q.1 : PoleAmbient p)) q v,
        mvfderiv (model p m) (fun q : Manifold p m => (q.2 : HopfAmbient m)) q v) := by
    convert! (hP.comp q hfst).mvfderiv_prodMk_apply (hH.comp q hsnd) v using 1
  have hpv : mvfderiv (model p m) (fun q : Manifold p m => (q.1 : PoleAmbient p)) q v =
      mvfderiv (𝓡 (p + 1)) (Subtype.val : PoleSphere p → PoleAmbient p) q.1 v.1 := by
    have hcomp := mvfderiv_comp_apply q hP hfst v
    rw [mfderiv_fst] at hcomp
    convert! hcomp using 1
  have hhv : mvfderiv (model p m) (fun q : Manifold p m => (q.2 : HopfAmbient m)) q v =
      mvfderiv (𝓡 (2 * m + 1)) (Subtype.val : HopfSphere m → HopfAmbient m) q.2 v.2 := by
    have hcomp := mvfderiv_comp_apply q hH hsnd v
    rw [mfderiv_snd] at hcomp
    convert! hcomp using 1
  exact hp.trans (Prod.ext hpv hhv)

theorem inclusion_injective_mfderiv {p m : ℕ} (q : Manifold p m) :
    Function.Injective (mfderiv (model p m) 𝓘(ℝ, Ambient p m) inclusion q) := by
  apply TauCeti.injective_mvfderiv_iff.mp
  intro v w h
  rw [inclusion_mvfderiv, inclusion_mvfderiv] at h
  apply Prod.ext
  · exact injective_mvfderiv_subtypeVal_sphere (n := p + 1) q.1 (congrArg Prod.fst h)
  · exact injective_mvfderiv_subtypeVal_sphere (n := 2 * m + 1) q.2 (congrArg Prod.snd h)

/-- A genuine global smooth positive metric on the fixed compact manifold
`S^(p+1) × S^(2m+1)`, formed by actual metric pullback. -/
def riemannianMetric (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    ContMDiffRiemannianMetric (model p m) ∞
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun q : Manifold p m => TangentSpace (model p m) q) :=
  (ambientMetric p m S hS).pullback inclusion
    (by simpa using inclusion_contMDiff p m) inclusion_injective_mfderiv

theorem riemannianMetric_inner {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Manifold p m)
    (v w : TangentSpace (model p m) q) :
    (riemannianMetric p m S hS).inner q v w = tensor S (inclusion q)
      (mvfderiv (model p m) inclusion q v) (mvfderiv (model p m) inclusion q w) := by
  rw [riemannianMetric, ContMDiffRiemannianMetric.pullback_inner, ambientMetric_inner]
  rfl

#print axioms tensor_positive
#print axioms tensor_contDiff
#print axioms ambientMetric
#print axioms inclusion_injective_mfderiv
#print axioms riemannianMetric

end
end RicciVerification.Compact
