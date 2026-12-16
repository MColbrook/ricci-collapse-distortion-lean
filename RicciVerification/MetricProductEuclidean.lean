module

public import RicciVerification.MetricProductLength
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Distance
public import TauCeti.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Sharp upper distance bound for Euclidean times an incomplete Riemannian
factor. The actual horizontal motion follows the primitive of the other
factor's speed. No inverse arc-length parameter, nonvanishing velocity,
complete-space hypothesis or existence of a minimizing geodesic is used.
Canonical FTC, path flattening and genuine product speed are reused from
Mathlib/Tau Ceti (Apache-2.0, their named source contributors). -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold TauCeti Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Geometry
noncomputable section

/-- The actual primitive of a continuous speed is C1, including its zeros. -/
theorem continuous_primitive_contDiff {s : ℝ → ℝ} (hs : Continuous s) :
    ContDiff ℝ 1 (fun t => ∫ r in (0:ℝ)..t,s r) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (hs.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt,?_⟩
  convert hs using 1
  funext t
  exact hs.deriv_integral s 0 t

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]

/-- An actual C1 factor path of positive length admits a synchronized
product path with the sharp Euclidean combination of the two lengths. -/
theorem riemannianEDist_euclidean_prod_le_curve_length
    (x x' : E) {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ) J 1 γ)
    (hL : 0 < ∫ t in (0:ℝ)..1, ‖curveVelocity J γ t‖) :
    Manifold.riemannianEDist ((𝓘(ℝ,E)).prod J) (x,γ 0) (x',γ 1) ≤
      ENNReal.ofReal (Real.sqrt ((dist x x')^2+
        (∫ t in (0:ℝ)..1, ‖curveVelocity J γ t‖)^2)) := by
  let s (t : ℝ) := ‖curveVelocity J γ t‖
  let L : ℝ := ∫ t in (0:ℝ)..1,s t
  have hL0 : 0 < L := hL
  have hLn : L ≠ 0 := hL0.ne'
  have hs : Continuous s := continuous_iff_continuousAt.mpr
    (fun t => (hγ t).continuousAt_norm_curveVelocity)
  let σ (t : ℝ) := (∫ r in (0:ℝ)..t,s r)/L
  have hσ : ContDiff ℝ 1 σ := (continuous_primitive_contDiff hs).div_const L
  have hσd (t : ℝ) : HasDerivAt σ (s t/L) t :=
    (hs.integral_hasStrictDerivAt 0 t).hasDerivAt.div_const L
  let η (t : ℝ) := x+σ t • (x'-x)
  have hη : ContDiff ℝ 1 η := contDiff_const.add (hσ.smul contDiff_const)
  have hηd (t : ℝ) : HasDerivAt η ((s t/L) • (x'-x)) t := by
    simpa only [η,Pi.add_apply,zero_add] using (hasDerivAt_const t x).fun_add ((hσd t).smul_const (x'-x))
  have hη0 : η 0=x := by simp [η,σ]
  have hη1 : η 1=x' := by simp [η,σ,L,hLn]
  have hspeedE (t : ℝ) : ‖curveVelocity 𝓘(ℝ,E) η t‖=(s t/L)*dist x x' := by
    rw [curveVelocity_eq_deriv,norm_tangentSpace_vectorSpace]
    change ‖deriv η t‖=_
    rw [(hηd t).deriv,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hL0.le)]
    rw [dist_eq_norm,←norm_neg (x'-x),neg_sub]
  have hprod : ContMDiff 𝓘(ℝ) ((𝓘(ℝ,E)).prod J) 1 (fun t => (η t,γ t)) :=
    hη.contMDiff.prodMk hγ
  have hspeed (t : ℝ) :
      ‖curveVelocity ((𝓘(ℝ,E)).prod J) (fun u => (η u,γ u)) t‖ =
        (s t/L)*Real.sqrt ((dist x x')^2+L^2) := by
    have hp := norm_product_curveVelocityWithin (s := Set.univ)
      (hη.contMDiff.mdifferentiableAt one_ne_zero (x := t)).mdifferentiableWithinAt
      (hγ.mdifferentiableAt one_ne_zero (x := t)).mdifferentiableWithinAt
    simp only [curveVelocityWithin_univ] at hp
    rw [hp,hspeedE]
    change Real.sqrt (((s t/L)*dist x x')^2+(s t)^2)=_
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg
      (div_nonneg (norm_nonneg _) hL0.le) (Real.sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [mul_pow,Real.sq_sqrt (add_nonneg (sq_nonneg (dist x x')) (sq_nonneg L))]
    change ((s t/L)^2)*(dist x x')^2+(s t)^2=((s t/L)^2)*((dist x x')^2+L^2)
    field_simp
    <;> ring
  have hd : Manifold.riemannianEDist ((𝓘(ℝ,E)).prod J) (x,γ 0) (x',γ 1) ≤
      Manifold.pathELength ((𝓘(ℝ,E)).prod J) (fun t => (η t,γ t)) 0 1 :=
    Manifold.riemannianEDist_le_pathELength hprod.contMDiffOn
      (Prod.ext hη0 rfl) (Prod.ext hη1 rfl) zero_le_one
  apply hd.trans_eq
  rw [hprod.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocity isOpen_univ
    (subset_univ _)]
  congr 1
  simp_rw [hspeed]
  rw [intervalIntegral.integral_mul_const]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  change (L*L⁻¹)*Real.sqrt ((dist x x')^2+L^2)=_
  rw [mul_inv_cancel₀ hLn,one_mul]

#print axioms continuous_primitive_contDiff
#print axioms riemannianEDist_euclidean_prod_le_curve_length
end
end RicciVerification.Geometry
