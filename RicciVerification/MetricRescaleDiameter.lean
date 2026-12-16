module

public import RicciVerification.MetricRescale
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-! Diameter of the actual divided metric on a compact metric space. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Geometry
noncomputable section

 theorem dividedMetric_diam_univ {X : Type*} (d : MetricSpace X) (L : ℝ) (hL : 0 < L)
    (hc : @CompactSpace X d.toUniformSpace.toTopologicalSpace) :
    @Metric.diam X (dividedMetric d L hL).toPseudoMetricSpace Set.univ =
      @Metric.diam X d.toPseudoMetricSpace Set.univ / L := by
  letI : MetricSpace X := d
  letI : PseudoMetricSpace X := d.toPseudoMetricSpace
  letI : PseudoEMetricSpace X := d.toPseudoEMetricSpace
  letI : CompactSpace X := hc
  have hD : 0 ≤ @Metric.diam X d.toPseudoMetricSpace Set.univ := Metric.diam_nonneg
  have hold (x y : X) : @dist X d.toDist x y ≤
      @Metric.diam X d.toPseudoMetricSpace Set.univ :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)
  letI : MetricSpace X := dividedMetric d L hL
  letI : PseudoMetricSpace X := (dividedMetric d L hL).toPseudoMetricSpace
  letI : PseudoEMetricSpace X := (dividedMetric d L hL).toPseudoEMetricSpace
  have hN : 0 ≤ @Metric.diam X (dividedMetric d L hL).toPseudoMetricSpace Set.univ :=
    Metric.diam_nonneg
  have hnew (x y : X) : @dist X d.toDist x y / L ≤
      @Metric.diam X (dividedMetric d L hL).toPseudoMetricSpace Set.univ :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (div_nonneg hD hL.le)
    intro x hx y hy
    exact div_le_div_of_nonneg_right (hold x y) hL.le
  · apply (div_le_iff₀ hL).mpr
    letI : MetricSpace X := d
    letI : PseudoMetricSpace X := d.toPseudoMetricSpace
    letI : PseudoEMetricSpace X := d.toPseudoEMetricSpace
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg hN hL.le)
    intro x hx y hy
    exact (div_le_iff₀ hL).mp (hnew x y)

#print axioms dividedMetric_diam_univ

end
end RicciVerification.Geometry
