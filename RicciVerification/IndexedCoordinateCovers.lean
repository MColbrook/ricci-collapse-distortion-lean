module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-! A proved finite-cover transfer from compact coordinate data.
A single finite net is fixed before the entire indexed family of centers and radii. Representatives
are selected inside the actual source ball, so no inverse coordinate map
or assumed metric covering assertion is used. Compact finite nets are
reused from pinned Mathlib's IsCompact.finite_cover_balls theorem.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Geometry
noncomputable section

 theorem uniform_covers_of_indexed_compact_coordinates {I X Y : Type*}
    [dX : MetricSpace X] [dY : MetricSpace Y] (o : I → X) (T : I → ℝ)
    (K : Set Y) (hK : IsCompact K) (f : I → X → Y) {η β : ℝ} (hη : 0<η) (hβ : 0<β)
    (hbound : ∀i : I,∀x : X,dist (o i) x<T i → f i x∈K)
    (hcontrol : ∀i : I,∀x y : X,dist (o i) x<T i → dist (o i) y<T i →
      dist (f i x) (f i y)<η → dist x y<β*T i) :
    ∃N : ℕ,∀i : I,∃centers : Finset X,centers.card≤N ∧
      (∀z∈centers,dist (o i) z<T i) ∧
      ∀x : X,dist (o i) x<T i → ∃z∈centers,dist x z<β*T i := by
  classical
  obtain ⟨s,hsK,hsfin,hscover⟩ := hK.finite_cover_balls (by linarith : 0<η/3)
  let s0 : Finset Y := hsfin.toFinset
  refine ⟨s0.card,?_⟩
  intro i
  let P (z : Y) : Prop := ∃x : X,dist (o i) x<T i ∧ dist (f i x) z<η/3
  let pick (z : Y) : X := if hp : P z then Classical.choose hp else o i
  let index : Finset Y := s0.filter P
  have hpick (z : Y) (hz : P z) : dist (o i) (pick z)<T i ∧ dist (f i (pick z)) z<η/3 := by
    have heq : pick z=Classical.choose hz := by simp [pick,hz]
    rw [heq]
    exact Classical.choose_spec hz
  refine ⟨index.image pick,?_,?_,?_⟩
  · exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact (hpick v (Finset.mem_filter.mp hv).2).1
  · intro x hx
    have hfx := hscover (hbound i x hx)
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hfx
    obtain ⟨hzs,hxz⟩ := Set.mem_iUnion.mp hz
    have hnear : dist (f i x) z<η/3 := hxz
    have hzP : P z := ⟨x,hx,hnear⟩
    have hzindex : z∈index := Finset.mem_filter.mpr ⟨by simpa only [s0,Set.Finite.mem_toFinset] using hzs,hzP⟩
    refine ⟨pick z,Finset.mem_image.mpr ⟨z,hzindex,rfl⟩,?_⟩
    obtain ⟨hinside,hclose⟩ := hpick z hzP
    apply hcontrol i x (pick z) hx hinside
    have ht := dist_triangle (f i x) z (f i (pick z))
    rw [dist_comm z] at ht
    linarith only [ht,hnear,hclose,hη]

#print axioms uniform_covers_of_indexed_compact_coordinates
end
end RicciVerification.Geometry