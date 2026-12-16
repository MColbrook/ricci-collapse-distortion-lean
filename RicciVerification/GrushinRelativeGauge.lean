module

public import RicciVerification.GrushinDeltaSupport
public import TauCeti.Topology.Frontier
public import Mathlib.Analysis.Convex.PathConnected

/-! Relative support for the quantitative polygon push.
The canonical frame gauges shrink to their closed triangle. This module proves
that, for a triangle contained in an open set with compact frontier, every
sufficiently small gauge push fixes the entire complement of that set.
The connected-frontier step reuses `IsPreconnected.subset_of_disjoint_frontier`
from Tau Ceti (Apache-2.0), commit c7c4564a2d2b8569c6b0b754ab2de02515355909.
No recursive Wu embedding is asserted by this support lemma. -/
@[expose] public section
noncomputable section
open Set Filter Topology
set_option maxHeartbeats 1500000

namespace Polygon.WuQuantitativeFrame
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[simp] theorem gauge_zero (F : Polygon.WuQuantitativeFrame V) (ε : ℝ) :
    F.gauge ε 0=0 := by
  simpa only [zero_smul,abs_zero] using F.gauge_smul_α (ε:=ε) 0

/-- A translated strict gauge sublevel set is convex. -/
theorem convex_gauge_sublevel (F : Polygon.WuQuantitativeFrame V)
    {ε : ℝ} (hε : 0<ε) (m : V) :
    Convex ℝ {x : V | F.gauge ε (x-m)<1} := by
  intro x hx y hy a b ha hb hab
  change F.gauge ε (a • x+b • y-m)<1
  have hcomb : a • x+b • y-m=a • (x-m)+b • (y-m) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,hab,one_smul]
  rw [hcomb]
  have hle := F.gauge_add_le hε (a • (x-m)) (b • (y-m))
  rw [F.gauge_smul ha,F.gauge_smul hb] at hle
  change F.gauge ε (x-m)<1 at hx
  change F.gauge ε (y-m)<1 at hy
  rcases eq_or_lt_of_le ha with hzero | hpos
  · have ha0 : a=0 := hzero.symm
    have hb1 : b=1 := by linarith
    simpa [ha0,hb1] using hy
  · have hax := mul_lt_mul_of_pos_left hx hpos
    have hby := mul_le_mul_of_nonneg_left hy.le hb
    linarith

/-- A strict gauge sublevel set cannot cross a frontier on which the gauge
is at least one, since it is connected and contains its centre. -/
theorem gauge_sublevel_subset_of_frontier (F : Polygon.WuQuantitativeFrame V)
    {ε : ℝ} (hε : 0<ε) {m : V} {U : Set V} (hm : m∈U)
    (hfront : ∀x∈frontier U,1≤F.gauge ε (x-m)) :
    {x : V | F.gauge ε (x-m)<1} ⊆ U := by
  apply (F.convex_gauge_sublevel hε m).isPreconnected.subset_of_disjoint_frontier
  · exact Set.disjoint_left.2 fun x hx hxf => (not_lt_of_ge (hfront x hxf)) hx
  · exact ⟨m,by simp,hm⟩

/-- If the closed triangle lies in an open set with compact frontier, then
all sufficiently small frame gauges are at least one outside that set.
This gives support in the open set, including pointwise fixation of its frontier. -/
theorem eventually_one_le_gauge_complement (F : Polygon.WuQuantitativeFrame V)
    {m : V} {U : Set V} (hU : IsOpen U) (hfront : IsCompact (frontier U))
    (hm : m∈U) (htriangle : ∀w,F.Mem w → w+m∈U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀x∉U,1≤F.gauge ε (x-m) := by
  have hfr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀x∈frontier U,1≤F.gauge ε (x-m) := by
    exact F.eventually_one_le_gauge_of_disjoint htriangle hfront
      (disjoint_frontier_iff_isOpen.2 hU)
  filter_upwards [hfr,Ioo_mem_nhdsGT one_pos] with ε hε hε01 x hx
  by_contra h
  exact hx (F.gauge_sublevel_subset_of_frontier hε01.1 hm hε (lt_of_not_ge h))

end Polygon.WuQuantitativeFrame
end
