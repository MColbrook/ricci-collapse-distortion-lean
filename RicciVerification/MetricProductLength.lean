module

public import RicciVerification.MetricRescaling
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Linarith

/-! Exact L2 lower distance bound for genuine Riemannian products, without
completeness assumptions. Canonical Bochner integration and the product
Riemannian tangent isometry are reused from Mathlib/Tau Ceti, Apache-2.0.
In particular no identification with the default maximum product metric is assumed. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Geometry
noncomputable section

/-- The genuine two-coordinate Bochner triangle inequality. -/
theorem l2_intervalIntegral_le {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    Real.sqrt ((∫ t in (0:ℝ)..1, f t)^2+(∫ t in (0:ℝ)..1, g t)^2) ≤
      ∫ t in (0:ℝ)..1, Real.sqrt (f t^2+g t^2) := by
  let v (t : ℝ) : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (f t,g t)
  have hfi : IntegrableOn f (Ioc 0 1) :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hgi : IntegrableOn g (Ioc 0 1) :=
    (hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hv : IntegrableOn v (Ioc 0 1) := by
    apply integrable_prodLp_iff.mpr
    exact ⟨hfi,hgi⟩
  have h := norm_integral_le_integral_norm v (μ := volume.restrict (Ioc 0 1))
  rw [WithLp.prod_norm_eq_of_L2,fst_integral_withLp hv,snd_integral_withLp hv] at h
  simp only [v,WithLp.prod_norm_eq_of_L2,WithLp.toLp_fst,WithLp.toLp_snd,Real.norm_eq_abs,sq_abs] at h
  simpa only [intervalIntegral.integral_of_le zero_le_one] using h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [MetricSpace M] [MetricSpace N]
  [ChartedSpace H M] [ChartedSpace K N] [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]

/-- The actual Riemannian product speed is the Euclidean combination of
factor speeds, including vanishing velocities and parameter endpoints. -/
theorem norm_product_curveVelocityWithin {γ : ℝ → M} {δ : ℝ → N} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s t)
    (hδ : MDifferentiableWithinAt 𝓘(ℝ) J δ s t) :
    ‖curveVelocityWithin (I.prod J) (fun u => (γ u,δ u)) s t‖ =
      Real.sqrt (‖curveVelocityWithin I γ s t‖^2+‖curveVelocityWithin J δ s t‖^2) := by
  have h := (tangentSpaceProdLinearIsometryEquiv (I := I) (J := J) (γ t,δ t)).norm_map
    (curveVelocityWithin (I.prod J) (fun u => (γ u,δ u)) s t)
  rw [tangentSpaceProdLinearIsometryEquiv_apply,
    tangentSpaceProdEquiv_curveVelocityWithin_prod hγ hδ,WithLp.prod_norm_eq_of_L2] at h
  exact h.symm


/-- Sharp product lower bound, requiring no completeness of either factor. -/
theorem ofReal_l2_le_riemannianEDist_prod
    [IsRiemannianManifold I M] [IsRiemannianManifold J N]
    (x x' : M) (y y' : N) :
    ENNReal.ofReal (Real.sqrt ((dist x x')^2+(dist y y')^2)) ≤
      Manifold.riemannianEDist (I.prod J) (x,y) (x',y') := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ => ?_
  let α (t : ℝ) := (γ t).1
  let β (t : ℝ) := (γ t).2
  have hα : ContMDiffOn 𝓘(ℝ) I 1 α (Icc 0 1) :=
    contMDiff_fst.comp_contMDiffOn hγ
  have hβ : ContMDiffOn 𝓘(ℝ) J 1 β (Icc 0 1) :=
    contMDiff_snd.comp_contMDiffOn hγ
  let a (t : ℝ) := ‖curveVelocityWithin I α (Icc 0 1) t‖
  let b (t : ℝ) := ‖curveVelocityWithin J β (Icc 0 1) t‖
  have ha : ContinuousOn a (Icc 0 1) :=
    hα.continuousOn_norm_curveVelocityWithin (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hb : ContinuousOn b (Icc 0 1) :=
    hβ.continuousOn_norm_curveVelocityWithin (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hdα := Manifold.riemannianEDist_le_pathELength hα
    (congrArg Prod.fst hγ0) (congrArg Prod.fst hγ1) zero_le_one
  have hdβ := Manifold.riemannianEDist_le_pathELength hβ
    (congrArg Prod.snd hγ0) (congrArg Prod.snd hγ1) zero_le_one
  rw [←IsRiemannianManifold.out (I := I),edist_dist,
    hα.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl] at hdα
  rw [←IsRiemannianManifold.out (I := J),edist_dist,
    hβ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl] at hdβ
  have hA : 0 ≤ ∫ t in (0:ℝ)..1,a t :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
  have hB : 0 ≤ ∫ t in (0:ℝ)..1,b t :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
  have hdA : dist x x' ≤ ∫ t in (0:ℝ)..1,a t :=
    (ENNReal.ofReal_le_ofReal_iff hA).mp hdα
  have hdB : dist y y' ≤ ∫ t in (0:ℝ)..1,b t :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp hdβ
  rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl]
  apply ENNReal.ofReal_le_ofReal
  calc
    Real.sqrt ((dist x x')^2+(dist y y')^2) ≤
        Real.sqrt ((∫ t in (0:ℝ)..1,a t)^2+(∫ t in (0:ℝ)..1,b t)^2) :=
      Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ dist_nonneg hdA 2)
        (pow_le_pow_left₀ dist_nonneg hdB 2))
    _ ≤ ∫ t in (0:ℝ)..1, Real.sqrt (a t^2+b t^2) := l2_intervalIntegral_le ha hb
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := by
        simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using ht
      exact (norm_product_curveVelocityWithin
        (hα.mdifferentiableOn one_ne_zero t ht')
        (hβ.mdifferentiableOn one_ne_zero t ht')).symm

#print axioms ofReal_l2_le_riemannianEDist_prod

#print axioms l2_intervalIntegral_le
#print axioms norm_product_curveVelocityWithin
end
end RicciVerification.Geometry
