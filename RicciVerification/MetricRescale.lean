module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp

/-! Actual metric rescaling with the original metric topology preserved
definitionally, for diameter-normalized compact spaces. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Geometry
noncomputable section

@[instance_reducible] def dividedMetric {X : Type*} (d : MetricSpace X) (L : ℝ) (hL : 0 < L) : MetricSpace X := by
  letI : MetricSpace X := d
  apply MetricSpace.ofDistTopology (fun x y : X => dist x y / L)
    (fun x => by rw [dist_self, zero_div])
    (fun x y => by rw [dist_comm x y])
    (fun x y z => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle x y z) hL.le)
  · intro s
    constructor
    · intro hs x hx
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hs x hx
      refine ⟨ε / L, div_pos hε hL, ?_⟩
      intro y hy
      apply hb
      change dist y x < ε
      rw [dist_comm]
      exact (div_lt_div_iff_of_pos_right hL).mp hy
    · intro hs
      apply Metric.isOpen_iff.mpr
      intro x hx
      obtain ⟨ε, hε, hb⟩ := hs x hx
      refine ⟨ε * L, mul_pos hε hL, ?_⟩
      intro y hy
      apply hb
      apply (div_lt_iff₀ hL).mpr
      simpa only [Metric.mem_ball, dist_comm] using hy
  · intro x y h
    apply dist_eq_zero.mp
    exact (div_eq_zero_iff.mp h).resolve_right hL.ne'

 theorem dividedMetric_dist {X : Type*} (d : MetricSpace X) (L : ℝ) (hL : 0 < L) (x y : X) :
    @dist X (dividedMetric d L hL).toDist x y = @dist X d.toDist x y / L := rfl

 theorem dividedMetric_topology {X : Type*} (d : MetricSpace X) (L : ℝ) (hL : 0 < L) :
    (dividedMetric d L hL).toUniformSpace.toTopologicalSpace =
      d.toUniformSpace.toTopologicalSpace := rfl

#print axioms dividedMetric
#print axioms dividedMetric_topology

end
end RicciVerification.Geometry