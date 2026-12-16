module

public import RicciVerification.ComparisonGH
public import RicciVerification.CompactPoleProjection
public import RicciVerification.CompactEquatorialTriple
public import RicciVerification.CollapseTriangleDeficit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matching lower GH collapse rate for the actual comparison k_S.

This adapts the independent source-metric proofs in CompactPoleProjection,
CompactAngleDistances, CompactEquatorialTriple and CompactGHLower.
The common pole coefficients and metric-independent sphere maps are
reused, but all derivative norms, path distances, diameters and GH spaces
here use the genuine comparison metric. The global projection controls
paths leaving the equator. No symmetry, distance or GH lower bound is
assumed. The pi estimate and GH correspondence are kernel-checked
Mathlib/Tau Ceti results (Apache-2.0). -/
@[expose] public section
open Bundle TauCeti.Manifold InnerProductGeometry
open scoped ContDiff Manifold NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace RicciVerification.Comparison
noncomputable section
open Compact
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension
local instance comparisonLowerNonempty (p m : ℕ) : Nonempty (Manifold p m) :=
  ⟨northPole (unitHopf m)⟩
local instance comparisonLowerIntervalNonempty : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0,le_rfl,zero_le_one⟩⟩

theorem pole_ambient_tensor_lower {p m : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (q : Manifold p m) (v : Compact.Ambient p m) :
    (S/2)*inner ℝ v.1 v.1 ≤ tensor S (Compact.inclusion q) v v := by
  have hb := mul_le_mul_of_nonneg_right (Compact.pole_weight_lower hS q)
    (real_inner_self_nonneg : 0 ≤ inner ℝ v.1 v.1)
  have hk : 0 ≤ (S^4*Compact.K S (Compact.inclusion q))*(v.1 0*v.1 0) :=
    mul_nonneg (mul_nonneg (by positivity) (Compact.K_pos S _).le) (mul_self_nonneg _)
  have hh : 0 ≤ inner ℝ v.2 v.2 := real_inner_self_nonneg
  rw [tensor_apply]
  linarith

theorem pole_metric_lower {p m : ℕ} {S : ℝ} (hS : 1 ≤ S)
    (q : Manifold p m) (u : TangentSpace (model p m) q) :
    (S/2)*inner ℝ (mvfderiv (model p m) inclusion q u).1
        (mvfderiv (model p m) inclusion q u).1 ≤
      (riemannianMetric p m S (by linarith)).inner q u u := by
  rw [riemannianMetric_inner]
  exact pole_ambient_tensor_lower hS q _

def scaledPoleProjection {p m : ℕ} (S : ℝ) (q : Manifold p m) : PoleAmbient p :=
  Real.sqrt (S/2) • (inclusion q).1

theorem scaledPoleProjection_contMDiff (p m : ℕ) (S : ℝ) :
    ContMDiff (model p m) 𝓘(ℝ, PoleAmbient p) ∞ (@scaledPoleProjection p m S) := by
  change ContMDiff (model p m) 𝓘(ℝ, PoleAmbient p) ∞
    (((Real.sqrt (S/2)) • (ContinuousLinearMap.fst ℝ (PoleAmbient p) (HopfAmbient m))) ∘ inclusion)
  exact (ContinuousLinearMap.contDiff _).contMDiff.comp (inclusion_contMDiff p m)

theorem scaledPoleProjection_mvfderiv {p m : ℕ} (S : ℝ) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    mvfderiv (model p m) (scaledPoleProjection S) q u =
      Real.sqrt (S/2) • (mvfderiv (model p m) inclusion q u).1 := by
  change mvfderiv (model p m)
    ((((Real.sqrt (S/2)) • (ContinuousLinearMap.fst ℝ (PoleAmbient p) (HopfAmbient m))) :
      Ambient p m →L[ℝ] PoleAmbient p) ∘ inclusion) q u = _
  rw [ContinuousLinearMap.mvfderiv_comp_apply _
    ((inclusion_contMDiff p m).mdifferentiableAt (by simp)) u]
  rfl

/-- The actual smooth ambient pole projection has the required Lipschitz
bound for the constructed Riemannian path metric at all points. -/
theorem scaledPoleProjection_lipschitz {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S (by linarith)
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S (by linarith)).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S (by linarith)).toPseudoEMetricSpace
    LipschitzWith 1 (@scaledPoleProjection p m S) := by
  have hs : 0 < S := by linarith
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hs
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoEMetricSpace
  letI : IsRiemannianManifold (model p m) (Manifold p m) := pathMetricSpace_isRiemannian p m S hs
  apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le
    ((scaledPoleProjection_contMDiff p m S).of_le (by simp)) one_ne_zero
  intro q u
  simp only [NNReal.coe_one, one_mul]
  rw [norm_tangentSpace_vectorSpace]
  change ‖mvfderiv (model p m) (scaledPoleProjection S) q u‖ ≤ ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [scaledPoleProjection_mvfderiv, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity : 0 ≤ S/2)]
  simpa only [real_inner_self_eq_norm_sq, (riemannianMetric p m S hs).norm_sq] using pole_metric_lower hS q u

/-- Actual source ambient separation from a global smooth projection. -/
theorem pole_chord_distance_lower {p m : ℕ} {S : ℝ} (hS : 1 ≤ S) (x y : Manifold p m) :
    Real.sqrt (S/2)*‖(x.1 : PoleAmbient p)-(y.1 : PoleAmbient p)‖ ≤
      @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x y := by
  have hs : 0 < S := by linarith
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoEMetricSpace
  have h := (scaledPoleProjection_lipschitz (p := p) (m := m) hS).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h
  change ‖Real.sqrt (S/2) • (x.1 : PoleAmbient p) -
      Real.sqrt (S/2) • (y.1 : PoleAmbient p)‖ ≤ _ at h
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  exact h

theorem sphere_image_distance_le_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n+1)] (hn : n ≠ 0)
    {p m : ℕ} {S C : ℝ} (hS : 0 < S) (hC : 0 < C)
    (f : Metric.sphere (0 : E) 1 → Manifold p m)
    (hf : ContMDiff (𝓡 n) (model p m) 1 f)
    (hmetric : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      (riemannianMetric p m S hS).inner (f x)
        (mfderiv (𝓡 n) (model p m) f x v) (mfderiv (𝓡 n) (model p m) f x v) ≤ C ^ 2 * ‖v‖ ^ 2)
    (x y : Metric.sphere (0 : E) 1) :
    @dist (Manifold p m) (pathMetricSpace p m S hS).toDist (f x) (f y) ≤
      C * angle (x : E) (y : E) := by
  letI : RiemannianBundle (fun q : Manifold p m => TangentSpace (model p m) q) :=
    metricRiemannianBundle p m S hS
  let Cnn : ℝ≥0 := ⟨C, hC.le⟩
  have hCn0 : Cnn ≠ 0 := by
    intro h
    have hc := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
    exact hC.ne' hc
  have hnorm : ∀ x : Metric.sphere (0 : E) 1, ∀ v : TangentSpace (𝓡 n) x,
      ‖mfderiv (𝓡 n) (model p m) f x v‖ ≤ Cnn * ‖v‖ := by
    intro x v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
    rw [(riemannianMetric p m S hS).norm_sq, mul_pow]
    exact hmetric x v
  have hdist := TauCeti.Manifold.riemannianEDist_le_mul hf hCn0 hnorm x y
  rw [TauCeti.riemannianEDist_sphere hn] at hdist
  have hcast : (Cnn : ℝ≥0∞) = ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hcast, ← ENNReal.ofReal_mul hC.le] at hdist
  have he : @edist (Manifold p m) (pathMetricSpace p m S hS).toEDist (f x) (f y) ≤
      ENNReal.ofReal (C * angle (x : E) (y : E)) := by
    rw [pathMetricSpace_edist_eq]
    exact hdist
  rw [@edist_dist (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (angle_nonneg _ _))).mp he

theorem angular_distance_le_angle {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S)
    (s : ℝ) (z : HopfSphere m) (x y : Cartesian.RoundSphere p) :
    @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist
      (angularMap S s z x) (angularMap S s z y) ≤
      Real.sqrt S * angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) := by
  apply sphere_image_distance_le_angle hp (by linarith) (Real.sqrt_pos.mpr (by linarith))
    (angularMap S s z) ((angularMap_contMDiff S s z).of_le (by simp))
  intro x v
  rw [Real.sq_sqrt (by linarith : 0 ≤ S)]
  exact angularMap_metric_le hS s z x v

theorem equator_pair_range {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S)
    (z : HopfSphere m) (x y : Cartesian.RoundSphere p)
    (hchord : ‖(x : Cartesian.AngularAmbient p)-(y : Cartesian.AngularAmbient p)‖ = Real.sqrt 3)
    (hangle : angle (x : Cartesian.AngularAmbient p) (y : Cartesian.AngularAmbient p) =
      2*Real.pi/3) :
    (6/5 : ℝ)*Real.sqrt S ≤
      @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist
        (angularMap S (Real.pi*S/2) z x) (angularMap S (Real.pi*S/2) z y) ∧
      @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist
        (angularMap S (Real.pi*S/2) z x) (angularMap S (Real.pi*S/2) z y) ≤
      (11/5 : ℝ)*Real.sqrt S := by
  have hs : 0 < S := by linarith
  constructor
  · have hl := pole_chord_distance_lower hS
      (angularMap S (Real.pi*S/2) z x) (angularMap S (Real.pi*S/2) z y)
    rw [equator_pole_chord hs, hchord] at hl
    apply le_trans ?_ hl
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le,
      Real.sq_sqrt (by positivity : 0 ≤ S/2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  · have hu := angular_distance_le_angle hp hS (Real.pi*S/2) z x y
    rw [hangle] at hu
    apply hu.trans
    have hpib : 2*Real.pi/3 ≤ (11/5 : ℝ) := by linarith [Real.pi_lt_d2]
    nlinarith [mul_le_mul_of_nonneg_left hpib (Real.sqrt_nonneg S)]

/-- Actual three-point configuration with positive triangle deficit. -/
theorem exists_three_equator_pair_range {p m : ℕ} (hp : 1 ≤ p) {S : ℝ} (hS : 1 ≤ S) :
    ∃ x y z : Manifold p m,
      ((6/5 : ℝ)*Real.sqrt S ≤ @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x y ∧
        @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x y ≤ (11/5 : ℝ)*Real.sqrt S) ∧
      ((6/5 : ℝ)*Real.sqrt S ≤ @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist y z ∧
        @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist y z ≤ (11/5 : ℝ)*Real.sqrt S) ∧
      ((6/5 : ℝ)*Real.sqrt S ≤ @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x z ∧
        @dist (Manifold p m) (pathMetricSpace p m S (by linarith)).toDist x z ≤ (11/5 : ℝ)*Real.sqrt S) := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := Collapse.exists_three_unit_directions hp
  have hp0 : p ≠ 0 := by omega
  exact ⟨angularMap S (Real.pi*S/2) (unitHopf m) x,
    angularMap S (Real.pi*S/2) (unitHopf m) y,
    angularMap S (Real.pi*S/2) (unitHopf m) z,
    equator_pair_range hp0 hS (unitHopf m) x y hxy.1 hxy.2,
    equator_pair_range hp0 hS (unitHopf m) y z hyz.1 hyz.2,
    equator_pair_range hp0 hS (unitHopf m) x z hxz.1 hxz.2⟩

theorem compactDiameter_le_five_pi {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S) :
    compactDiameter (p := p) (m := m) (S := S) (by linarith) ≤ 5*Real.pi*S := by
  have hroot : Real.sqrt S ≤ S := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ S), Real.sqrt_nonneg S]
  have h := compactDiameter_upper (m := m) hp hS
  nlinarith [mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 4*Real.pi)]

/-- Canonical GH lower estimate for the actual smooth comparison metric
scaled by its actual diameter. -/
theorem normalized_gh_lower {p m : ℕ} (hp : 1 ≤ p) {S : ℝ} (hS : 1 ≤ S) :
    letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S (by linarith)
    letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S (by linarith)).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S (by linarith)).toPseudoEMetricSpace
    1/(150*Real.pi*Real.sqrt S) ≤
      GromovHausdorff.ghDist (Manifold p m) (Set.Icc (0 : ℝ) 1) := by
  have hs : 0 < S := by linarith
  let D := compactDiameter (p := p) (m := m) hs
  have hD : 0 < D := compactDiameter_pos hs
  have hDu : D ≤ 5*Real.pi*S := compactDiameter_le_five_pi (by omega) hS
  letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hs).toPseudoEMetricSpace
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := exists_three_equator_pair_range (m := m) hp hS
  have hb (a b : Manifold p m)
      (h : (6/5 : ℝ)*Real.sqrt S ≤ compactDistance hs a b ∧
        compactDistance hs a b ≤ (11/5 : ℝ)*Real.sqrt S) :
      ((6/5 : ℝ)*Real.sqrt S)/D ≤ dist a b ∧
        dist a b ≤ ((11/5 : ℝ)*Real.sqrt S)/D := by
    rw [normalizedMetricSpace_dist]
    exact ⟨div_le_div_of_nonneg_right h.1 hD.le, div_le_div_of_nonneg_right h.2 hD.le⟩
  have hgh := Collapse.triangle_range_gh_lower
    (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ)) isometry_subtypeVal x y z
    (hb x y hxy) (hb y z hyz) (hb x z hxz)
  have he : (2*(((6/5 : ℝ)*Real.sqrt S)/D)-((11/5 : ℝ)*Real.sqrt S)/D)/6 =
      Real.sqrt S/(30*D) := by field_simp [hD.ne'] <;> ring
  rw [he] at hgh
  have hden : 30*D ≤ 150*Real.pi*S := by nlinarith
  have hbound := div_le_div_of_nonneg_left (Real.sqrt_nonneg S)
    (by positivity : 0 < 30*D) hden
  have hidentity : Real.sqrt S/(150*Real.pi*S) = 1/(150*Real.pi*Real.sqrt S) := by
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr hs).ne']
    <;> nlinarith [Real.sq_sqrt hs.le]
  rw [hidentity] at hbound
  exact hbound.trans hgh

theorem normalizedGHDistance_lower {p m : ℕ} (hp : 1 ≤ p) {S : ℝ} (hS : 1 ≤ S) :
    1/(150*Real.pi*Real.sqrt S) ≤ normalizedGHDistance p m S := by
  have hs : 0 < S := by linarith
  simpa only [normalizedGHDistance, dif_pos hs] using normalized_gh_lower (m := m) hp hS

/-- Explicit two-sided sharp S^(-1/2) collapse rate for k_S. -/
theorem normalizedGHDistance_two_sided {p m : ℕ} (hp : 1 ≤ p) {S : ℝ} (hS : 1 ≤ S) :
    1/(150*Real.pi*Real.sqrt S) ≤ normalizedGHDistance p m S ∧
      normalizedGHDistance p m S ≤ 4/Real.sqrt S :=
  ⟨normalizedGHDistance_lower hp hS, normalizedGHDistance_le (by omega) hS⟩

#print axioms pole_chord_distance_lower
#print axioms angular_distance_le_angle
#print axioms exists_three_equator_pair_range
#print axioms normalized_gh_lower
#print axioms normalizedGHDistance_two_sided

end
end RicciVerification.Comparison