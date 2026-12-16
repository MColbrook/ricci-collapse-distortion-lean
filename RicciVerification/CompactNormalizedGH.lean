module

public import RicciVerification.CompactProjectionApproximation
public import RicciVerification.MetricRescale
public import RicciVerification.MetricProjectionGH
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual diameter normalization and convergence of the compact metrics
to the unit interval in canonical Gromov--Hausdorff distance. The source
metric is divided by its actual diameter; no comparison or limit is an
assumption in the construction. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension
local instance compactManifoldNonempty (p m : ℕ) : Nonempty (Manifold p m) :=
  ⟨northPole (unitHopf m)⟩
local instance compactUnitIntervalNonempty : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0, le_rfl, zero_le_one⟩⟩

 def compactDiameter {p m : ℕ} {S : ℝ} (hS : 0 < S) : ℝ :=
  @Metric.diam (Manifold p m) (pathMetricSpace p m S hS).toPseudoMetricSpace Set.univ

 theorem compactDiameter_lower {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    Real.pi * S ≤ compactDiameter (p := p) (m := m) hS :=
  diameter_lower (p := p) (m := m) hS

 theorem compactDiameter_pos {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    0 < compactDiameter (p := p) (m := m) hS :=
  (mul_pos Real.pi_pos hS).trans_le (compactDiameter_lower (p := p) (m := m) hS)

 theorem projection_distance_le_length {p m : ℕ} {S : ℝ} (hS : 0 < S) (x y : Manifold p m) :
    dist (meridianProjection S x) (meridianProjection S y) ≤ Real.pi * S := by
  have hx := meridianProjection_mem_interval hS.le x
  have hy := meridianProjection_mem_interval hS.le y
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

 theorem compactDiameter_upper {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S) :
    compactDiameter (p := p) (m := m) (S := S) (by linarith) ≤ Real.pi * S + 4 * Real.pi * Real.sqrt S := by
  have hs : 0 < S := by linarith
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoEMetricSpace
  change Metric.diam (Set.univ : Set (Manifold p m)) ≤ Real.pi * S + 4 * Real.pi * Real.sqrt S
  apply Metric.diam_le_of_forall_dist_le
    (by positivity : 0 ≤ Real.pi * S + 4 * Real.pi * Real.sqrt S)
  intro x hx y hy
  have hpair := (abs_le.mp (projected_pair_distance_bound hp hS x y)).2
  have hline := projection_distance_le_length hs x y
  change compactDistance hs x y ≤ _
  linarith

@[instance_reducible] def normalizedMetricSpace (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    MetricSpace (Manifold p m) :=
  Geometry.dividedMetric (pathMetricSpace p m S hS) (compactDiameter (p := p) (m := m) hS) (compactDiameter_pos (p := p) (m := m) hS)

 theorem normalizedMetricSpace_dist {p m : ℕ} {S : ℝ} (hS : 0 < S) (x y : Manifold p m) :
    @dist (Manifold p m) (normalizedMetricSpace p m S hS).toDist x y =
      compactDistance hS x y / compactDiameter (p := p) (m := m) hS := rfl

 theorem normalizedMetricSpace_topology (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    (normalizedMetricSpace p m S hS).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Manifold p m)) := rfl

 def normalizedProjection {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Manifold p m) : Set.Icc (0 : ℝ) 1 :=
  ⟨meridianProjection S q / (Real.pi * S), by
    have hb := meridianProjection_mem_interval hS.le q
    have hL : 0 < Real.pi * S := mul_pos Real.pi_pos hS
    exact ⟨div_nonneg hb.1 hL.le, (div_le_one hL).mpr hb.2⟩⟩

 theorem normalizedProjection_dist {p m : ℕ} {S : ℝ} (hS : 0 < S) (x y : Manifold p m) :
    dist (normalizedProjection hS x) (normalizedProjection hS y) =
      dist (meridianProjection S x) (meridianProjection S y) / (Real.pi * S) := by
  change |meridianProjection S x / (Real.pi * S) - meridianProjection S y / (Real.pi * S)| = _
  rw [← sub_div, abs_div, abs_of_pos (mul_pos Real.pi_pos hS), Real.dist_eq]

 theorem normalizedProjection_surjective {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    Function.Surjective (@normalizedProjection p m S hS) := by
  intro t
  refine ⟨meridianCurve S (unitHopf m) (Real.pi * S * (t : ℝ)), ?_⟩
  apply Subtype.ext
  have hL : 0 < Real.pi * S := mul_pos Real.pi_pos hS
  have ht : Real.pi * S * (t : ℝ) ∈ Set.Icc 0 (Real.pi * S) :=
    ⟨mul_nonneg hL.le t.property.1, by nlinarith [t.property.2]⟩
  change meridianProjection S (meridianCurve S (unitHopf m) (Real.pi * S * (t : ℝ))) /
    (Real.pi * S) = (t : ℝ)
  rw [meridianProjection_curve hS (unitHopf m) ht]
  field_simp [Real.pi_pos.ne', hS.ne']

 theorem normalized_pair_distance_bound {p m : ℕ} (hp : p ≠ 0) {S : ℝ}
    (hS : 1 ≤ S) (x y : Manifold p m) :
    |@dist (Manifold p m) (normalizedMetricSpace p m S (by linarith)).toDist x y -
      dist (normalizedProjection (by linarith : 0 < S) x)
        (normalizedProjection (by linarith : 0 < S) y)| ≤ 8 / Real.sqrt S := by
  have hs : 0 < S := by linarith
  have hL : 0 < Real.pi * S := mul_pos Real.pi_pos hs
  have hd := Geometry.normalized_discrepancy hL (compactDiameter_lower (p := p) (m := m) hs)
    (compactDiameter_upper (p := p) (m := m) hp hS) (by positivity : 0 ≤ 4 * Real.pi * Real.sqrt S)
    (dist_nonneg : 0 ≤ dist (meridianProjection S x) (meridianProjection S y))
    (projection_distance_le_length hs x y) (projected_pair_distance_bound hp hS x y)
  have he : 2 * (4 * Real.pi * Real.sqrt S) / (Real.pi * S) = 8 / Real.sqrt S := by
    calc
      _ = 8 * Real.sqrt S / S := by field_simp [Real.pi_pos.ne', hs.ne'] <;> ring
      _ = 8 * Real.sqrt S / (Real.sqrt S) ^ 2 := by rw [Real.sq_sqrt hs.le]
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hs).ne'] <;> ring
  rw [he] at hd
  simpa only [normalizedMetricSpace_dist, normalizedProjection_dist] using hd

 theorem normalized_gh_upper {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S) :
    letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S (by linarith)
    letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S (by linarith)).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S (by linarith)).toPseudoEMetricSpace
    GromovHausdorff.ghDist (Manifold p m) (Set.Icc (0 : ℝ) 1) ≤ 4 / Real.sqrt S := by
  have hs : 0 < S := by linarith
  letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hs).toPseudoEMetricSpace
  letI : Nonempty (Manifold p m) := ⟨northPole (unitHopf m)⟩
  letI : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have h := Geometry.surjective_gh_upper (normalizedProjection (p := p) (m := m) hs)
    (normalizedProjection_surjective (p := p) (m := m) hs)
    (by positivity : 0 ≤ 8 / Real.sqrt S) (normalized_pair_distance_bound (m := m) hp hS)
  exact h.trans_eq (by ring)

 def normalizedGHDistance (p m : ℕ) (S : ℝ) : ℝ :=
  if hS : 0 < S then
    letI : MetricSpace (Manifold p m) := normalizedMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (normalizedMetricSpace p m S hS).toPseudoEMetricSpace
    GromovHausdorff.ghDist (Manifold p m) (Set.Icc (0 : ℝ) 1)
  else 0

 theorem normalizedGHDistance_le {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S) :
    normalizedGHDistance p m S ≤ 4 / Real.sqrt S := by
  have hs : 0 < S := by linarith
  simpa only [normalizedGHDistance, dif_pos hs] using normalized_gh_upper (m := m) hp hS

/-- The actual diameter-normalized compact metrics converge to the unit
interval in canonical GH distance, in the explicit epsilon definition. -/
theorem normalized_GH_converges (p m : ℕ) (hp : p ≠ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ S₀ : ℝ, 1 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S → normalizedGHDistance p m S ≤ ε := by
  intro ε hε
  refine ⟨max 1 ((4 / ε) ^ 2), le_max_left _ _, ?_⟩
  intro S hS
  have hs1 : 1 ≤ S := (le_max_left _ _).trans hS
  have hs : 0 < S := by linarith
  have hsq : (4 / ε) ^ 2 ≤ S := (le_max_right _ _).trans hS
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity : 0 ≤ 4 / ε)] at hroot
  have hb : 4 / Real.sqrt S ≤ ε := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hs)).mpr
    have hmul := mul_le_mul_of_nonneg_left hroot hε.le
    have heq : ε * (4 / ε) = 4 := by field_simp
    rw [heq] at hmul
    nlinarith
  exact (normalizedGHDistance_le hp hs1).trans hb

#print axioms normalizedMetricSpace_topology
#print axioms normalizedProjection_surjective
#print axioms normalized_pair_distance_bound
#print axioms normalized_gh_upper
#print axioms normalized_GH_converges

end
end RicciVerification.Compact