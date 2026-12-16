module

public import RicciVerification.ComparisonFiberGeometry
public import RicciVerification.ComparisonNormalized
public import RicciVerification.CompactProjectionApproximation
public import RicciVerification.MetricProjectionGH
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual diameter-normalized GH collapse of the comparison k_S.

The proofs adapt the checked projection/normalization arguments in
CompactProjectionApproximation, CompactNormalizedGH and
CompactNormalizedGeometry, while explicitly installing the comparison
metric for every source distance. Only common metric-independent sphere
maps are reused. The true canonical GH distance to [0,1] is bounded by
4/sqrt S and tends to zero; no distance or convergence bound is assumed. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace RicciVerification.Comparison
noncomputable section
open Compact
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension
local instance comparisonManifoldNonempty (p m : ℕ) : Nonempty (Manifold p m) :=
  ⟨northPole (unitHopf m)⟩
local instance comparisonUnitIntervalNonempty : Nonempty (Set.Icc (0 : ℝ) 1) :=
  ⟨⟨0,le_rfl,zero_le_one⟩⟩

 theorem representative_distance_continuous {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    Continuous (fun q : Manifold p m => compactDistance hS q (meridianRepresentative S q)) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  exact continuous_id.dist (meridianRepresentative_continuous p m S)

 theorem meridianRepresentative_distance_away {p m : ℕ} (hp : p ≠ 0) {S : ℝ}
    (hS : 1 ≤ S) (q : Manifold p m) (hq : AwayFromPoles q) :
    compactDistance (by linarith : 0 < S) q (meridianRepresentative S q) ≤
      2 * Real.pi * Real.sqrt S := by
  have hs : 0 < S := by linarith
  obtain ⟨a, ha, heq⟩ := meridianSphereMap_covers_awayFromPoles hs q hq
  subst q
  have hproj := meridianProjection_meridian hs a ⟨ha.1.le, ha.2.le⟩
  change compactDistance hs (meridianSphereMap S a)
    (meridianCurve S (unitHopf m) (meridianProjection S (meridianSphereMap S a))) ≤ _
  rw [hproj]
  exact same_meridian_fibre_distance hp hS a.1.1 a.2 (unitDirection p) a.1.2 (unitHopf m)

 theorem meridianRepresentative_distance {p m : ℕ} (hp : p ≠ 0) {S : ℝ}
    (hS : 1 ≤ S) (q : Manifold p m) :
    compactDistance (by linarith : 0 < S) q (meridianRepresentative S q) ≤
      2 * Real.pi * Real.sqrt S := by
  have hs : 0 < S := by linarith
  have hclosed : IsClosed {q : Manifold p m |
      compactDistance hs q (meridianRepresentative S q) ≤ 2 * Real.pi * Real.sqrt S} :=
    isClosed_le (representative_distance_continuous hs) continuous_const
  have hsubset : {q : Manifold p m | AwayFromPoles q} ⊆
      {q : Manifold p m | compactDistance hs q (meridianRepresentative S q) ≤
        2 * Real.pi * Real.sqrt S} := fun q hq => meridianRepresentative_distance_away hp hS q hq
  exact (closure_minimal hsubset hclosed) (awayFromPoles_dense p m q)

 theorem projected_pair_distance_bound {p m : ℕ} (hp : p ≠ 0) {S : ℝ}
    (hS : 1 ≤ S) (x y : Manifold p m) :
    |compactDistance (by linarith : 0 < S) x y -
      dist (meridianProjection S x) (meridianProjection S y)| ≤ 4 * Real.pi * Real.sqrt S := by
  have hs : 0 < S := by linarith
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hs
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hs).toPseudoEMetricSpace
  have hlow := (meridianProjection_lipschitz (p := p) (m := m) hs).dist_le_mul x y
  have hline := (meridianCurve_lipschitz (p := p) hs (unitHopf m)).dist_le_mul
    (meridianProjection S x) (meridianProjection S y)
  simp only [NNReal.coe_one, one_mul] at hlow hline
  change dist (meridianProjection S x) (meridianProjection S y) ≤ compactDistance hs x y at hlow
  change compactDistance hs (meridianRepresentative S x) (meridianRepresentative S y) ≤
    dist (meridianProjection S x) (meridianProjection S y) at hline
  have hx := meridianRepresentative_distance hp hS x
  have hy := meridianRepresentative_distance hp hS y
  have hT1 := @dist_triangle (Manifold p m) (pathMetricSpace p m S hs).toPseudoMetricSpace
    x (meridianRepresentative S x) y
  have hT2 := @dist_triangle (Manifold p m) (pathMetricSpace p m S hs).toPseudoMetricSpace
    (meridianRepresentative S x) (meridianRepresentative S y) y
  have hcomm := @dist_comm (Manifold p m) (pathMetricSpace p m S hs).toPseudoMetricSpace
    (meridianRepresentative S y) y
  change compactDistance hs (meridianRepresentative S y) y =
    compactDistance hs y (meridianRepresentative S y) at hcomm
  change compactDistance hs x y ≤ compactDistance hs x (meridianRepresentative S x) +
    compactDistance hs (meridianRepresentative S x) y at hT1
  change compactDistance hs (meridianRepresentative S x) y ≤
    compactDistance hs (meridianRepresentative S x) (meridianRepresentative S y) +
      compactDistance hs (meridianRepresentative S y) y at hT2
  have hpos : 0 ≤ Real.pi * Real.sqrt S := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith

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

 theorem normalizedMetricSpace_dist {p m : ℕ} {S : ℝ} (hS : 0 < S) (x y : Manifold p m) :
    @dist (Manifold p m) (normalizedMetricSpace p m S hS).toDist x y =
      compactDistance hS x y / compactDiameter (p := p) (m := m) hS := rfl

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

 theorem normalizedGHDistance_nonneg (p m : ℕ) (S : ℝ) :
    0 ≤ normalizedGHDistance p m S := by
  unfold normalizedGHDistance
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

/-- Canonical GH convergence as a filter limit for the actual diameter-one
metrics, with every source parameter retained. -/
 theorem normalizedGHDistance_tendsto (p m : ℕ) (hp : p ≠ 0) :
    Filter.Tendsto (normalizedGHDistance p m) Filter.atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨S₀, hS₀, hb⟩ := normalized_GH_converges p m hp (ε / 2) (by linarith)
  refine ⟨S₀, ?_⟩
  intro S hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (normalizedGHDistance_nonneg p m S)]
  exact (hb S hS).trans_lt (by linarith)

#print axioms meridianRepresentative_distance
#print axioms projected_pair_distance_bound
#print axioms compactDiameter_upper
#print axioms normalized_pair_distance_bound
#print axioms normalized_gh_upper
#print axioms normalizedGHDistance_tendsto

end
end RicciVerification.Comparison