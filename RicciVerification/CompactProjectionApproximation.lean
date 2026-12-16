module

public import RicciVerification.CompactFiberDistances

/-! A genuine interval projection with uniformly small fibres for the
actual compact Riemannian path metric. All point-pair distances select the
constructed metric explicitly. No Ricci or convergence conclusion is an
assumption in these estimates. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

 def compactDistance {p m : ℕ} {S : ℝ} (hS : 0 < S) (x y : Manifold p m) : ℝ :=
  @dist (Manifold p m) (pathMetricSpace p m S hS).toDist x y

 theorem same_meridian_fibre_distance {p m : ℕ} (hp : p ≠ 0) {S : ℝ} (hS : 1 ≤ S)
    (s : ℝ) (x y : Cartesian.RoundSphere p) (z w : HopfSphere m) :
    compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), x))
      (meridianSphereMap S ((s, w), y)) ≤ 2 * Real.pi * Real.sqrt S := by
  have hA := angular_distance_le hp hS s z x y
  have hH := hopf_distance_le hS s y z w
  have hT := @dist_triangle (Manifold p m) (pathMetricSpace p m S (by linarith)).toPseudoMetricSpace
    (meridianSphereMap S ((s, z), x)) (meridianSphereMap S ((s, z), y))
    (meridianSphereMap S ((s, w), y))
  change compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), x))
    (meridianSphereMap S ((s, z), y)) ≤ Real.pi * Real.sqrt S at hA
  change compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), y))
    (meridianSphereMap S ((s, w), y)) ≤ Real.pi * Real.sqrt S at hH
  change compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), x))
    (meridianSphereMap S ((s, w), y)) ≤
      compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), x))
        (meridianSphereMap S ((s, z), y)) +
      compactDistance (by linarith : 0 < S) (meridianSphereMap S ((s, z), y))
        (meridianSphereMap S ((s, w), y)) at hT
  linarith

 theorem meridianProjection_meridian {p m : ℕ} {S : ℝ} (hS : 0 < S)
    (a : MeridianDomain p m) (hs : a.1.1 ∈ Set.Icc 0 (Real.pi * S)) :
    meridianProjection S (meridianSphereMap S a) = a.1.1 := by
  have he : meridianProjection S (meridianSphereMap S a) =
      meridianProjection S (meridianCurve (p := p) S a.1.2 a.1.1) := rfl
  exact he.trans (meridianProjection_curve hS a.1.2 hs)

 theorem meridianProjection_continuous (p m : ℕ) (S : ℝ) :
    Continuous (@meridianProjection p m S) :=
  continuous_const.mul (Real.continuous_arccos.comp (height_contMDiff p m).continuous)

 theorem meridianProjection_mem_interval {p m : ℕ} {S : ℝ} (hS : 0 ≤ S)
    (q : Manifold p m) : meridianProjection S q ∈ Set.Icc 0 (Real.pi * S) := by
  constructor
  · exact mul_nonneg hS (Real.arccos_nonneg _)
  · simpa only [meridianProjection, mul_comm] using
      mul_le_mul_of_nonneg_left (Real.arccos_le_pi (height q)) hS

 def meridianRepresentative {p m : ℕ} (S : ℝ) (q : Manifold p m) : Manifold p m :=
  meridianCurve S (unitHopf m) (meridianProjection S q)

 theorem meridianRepresentative_continuous (p m : ℕ) (S : ℝ) :
    Continuous (@meridianRepresentative p m S) :=
  (meridianCurve_contMDiff S (unitHopf m)).continuous.comp (meridianProjection_continuous p m S)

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

#print axioms angularMap_metric_le
#print axioms hopfMap_metric_le
#print axioms sphere_image_distance_le
#print axioms angular_distance_le
#print axioms hopf_distance_le
#print axioms same_meridian_fibre_distance
#print axioms meridianRepresentative_distance
#print axioms projected_pair_distance_bound

end
end RicciVerification.Compact