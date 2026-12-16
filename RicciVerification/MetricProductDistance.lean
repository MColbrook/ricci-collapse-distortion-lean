module

public import RicciVerification.MetricRescaling
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Tactic.Linarith

/-! A sharp Euclidean-product upper bound for genuine intrinsic product
Riemannian distance. Two actual minimizing constant-speed factor curves
are synchronized on [0,1]; the actual product speed is their Euclidean
norm. Reused canonical results: Tau Ceti minimizing geodesics, product
inner product/velocity, and constant-speed length (Apache-2.0; Tau Ceti
contributors; Axel Delaval, Zhiyuan Zhang and Leheng Chen).
No identity with the ordinary max product metric is assumed. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff ENNReal Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000
namespace RicciVerification.Geometry
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [MetricSpace M] [MetricSpace N] [CompleteSpace M] [CompleteSpace N]
  [ChartedSpace H M] [ChartedSpace K N] [IsManifold I ∞ M] [IsManifold J ∞ N]

section Installed
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle J ∞ F (TangentSpace J : N → Type _)]
  [IsRiemannianManifold I M] [IsRiemannianManifold J N]

theorem riemannianEDist_prod_le_l2 (x x' : M) (y y' : N) :
    _root_.Manifold.riemannianEDist (I.prod J) (x,y) (x',y') ≤
      ENNReal.ofReal (Real.sqrt ((dist x x')^2+(dist y y')^2)) := by
  obtain ⟨γ, _, hγ, hγ0, hγ1, hγspeed⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) zero_lt_one x x'
  obtain ⟨δ, _, hδ, hδ0, hδ1, hδspeed⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := J) zero_lt_one y y'
  have hprod : ContMDiff 𝓘(ℝ) (I.prod J) 2 (fun t => (γ t,δ t)) := hγ.prodMk hδ
  have hspeed (t : ℝ) :
      ‖curveVelocity (I.prod J) (fun r => (γ r,δ r)) t‖ =
        Real.sqrt ((dist x x')^2+(dist y y')^2) := by
    have hvel : tangentSpaceProdEquiv (γ t,δ t)
        (curveVelocity (I.prod J) (fun r => (γ r,δ r)) t) =
        (curveVelocity I γ t,curveVelocity J δ t) := by
      simpa only [curveVelocityWithin_univ] using
        tangentSpaceProdEquiv_curveVelocityWithin_prod (I := I) (J := J) (s := Set.univ)
          (hγ.mdifferentiable (by norm_num) t).mdifferentiableWithinAt
          (hδ.mdifferentiable (by norm_num) t).mdifferentiableWithinAt
    have hi := inner_tangentSpace_prod (γ t,δ t)
      (curveVelocity (I.prod J) (fun r => (γ r,δ r)) t)
      (curveVelocity (I.prod J) (fun r => (γ r,δ r)) t)
    rw [hvel] at hi
    simp only [real_inner_self_eq_norm_sq, hγspeed, hδspeed, sub_zero, div_one] at hi
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (dist x x')) (sq_nonneg (dist y y')))
    nlinarith [norm_nonneg (curveVelocity (I.prod J) (fun r => (γ r,δ r)) t),
      Real.sqrt_nonneg ((dist x x')^2+(dist y y')^2)]
  have hd := _root_.Manifold.riemannianEDist_le_pathELength
    (hprod.of_le (by norm_num)).contMDiffOn rfl rfl zero_le_one
  rw [pathELength_eq_of_norm_curveVelocity_eq (fun t _ => hspeed t)] at hd
  simpa only [hγ0, hδ0, hγ1, hδ1, sub_zero, ENNReal.ofReal_one, mul_one] using hd
end Installed

/-- Explicit supplied-metric adapter for complete actual factor metrics.
The product's intrinsic distance is evaluated in its supplied smooth
product metric, independently of any ordinary product MetricSpace. -/
theorem intrinsicEDist_prod_le_l2
    (gM : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (gN : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
    (hdistM : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gM.toRiemannianMetric⟩
      IsRiemannianManifold I M)
    (hdistN : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gN.toRiemannianMetric⟩
      IsRiemannianManifold J N)
    (x x' : M) (y y' : N) :
    MetricScaling.intrinsicEDist (gM.prodTangentSpace gN) (x,y) (x',y') ≤
      ENNReal.ofReal (Real.sqrt ((dist x x')^2+(dist y y')^2)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gM.toRiemannianMetric⟩
  letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨gN.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨gM.inner,gM.contMDiff,fun _ _ _ => rfl⟩
  letI : IsContMDiffRiemannianBundle J ∞ F (TangentSpace J : N → Type _) :=
    ⟨gN.inner,gN.contMDiff,fun _ _ _ => rfl⟩
  letI : IsRiemannianManifold I M := hdistM
  letI : IsRiemannianManifold J N := hdistN
  have h := riemannianEDist_prod_le_l2 (I := I) (J := J) x x' y y'
  have hdiag (q : M × N) (v : TangentSpace (I.prod J) q) :
      (gM.prodTangentSpace gN).inner q v v = ‖v‖^2 := by
    rw [ContMDiffRiemannianMetric.prodTangentSpace_inner,
      ← real_inner_self_eq_norm_sq,inner_tangentSpace_prod]
    rfl
  have hd := TauCeti.WithMetric.riemannianEDist_toWithMetric_eq_mul
    (g := gM.prodTangentSpace gN) (C := 1) one_ne_zero
    (fun q v => by simpa only [NNReal.coe_one,one_pow,one_mul] using hdiag q v)
    (x,y) (x',y')
  rw [ContMDiffRiemannianMetric.riemannianEDist_toWithMetric_eq] at hd
  simp only [ENNReal.coe_one,one_mul] at hd
  exact hd.le.trans h

#print axioms riemannianEDist_prod_le_l2
#print axioms intrinsicEDist_prod_le_l2
end
end RicciVerification.Geometry
