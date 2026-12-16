module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-! A proved finite-cover transfer from compact coordinate data.
A single finite net is fixed before the source radius. Representatives
are selected inside the actual source ball, so no inverse coordinate map
or assumed metric covering assertion is used. Compact finite nets are
reused from pinned Mathlib's IsCompact.finite_cover_balls theorem.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Geometry
noncomputable section

 theorem uniform_origin_covers_of_compact_coordinates {X Y : Type*}
    [dX : MetricSpace X] [dY : MetricSpace Y] (o : X) (K : Set Y) (hK : IsCompact K)
    (f : ℝ → X → Y) {η β : ℝ} (hη : 0<η) (hβ : 0<β)
    (hbound : ∀T : ℝ,0<T → ∀x : X,dist o x<T → f T x∈K)
    (hcontrol : ∀T : ℝ,0<T → ∀x y : X,dist o x<T → dist o y<T →
      dist (f T x) (f T y)<η → dist x y<β*T) :
    ∃N : ℕ,∀T : ℝ,0<T → ∃centers : Finset X,centers.card≤N ∧
      (∀z∈centers,dist o z<T) ∧
      ∀x : X,dist o x<T → ∃z∈centers,dist x z<β*T := by
  classical
  obtain ⟨s,hsK,hsfin,hscover⟩ := hK.finite_cover_balls (by linarith : 0<η/3)
  let s0 : Finset Y := hsfin.toFinset
  refine ⟨s0.card,?_⟩
  intro T hT
  let P (z : Y) : Prop := ∃x : X,dist o x<T ∧ dist (f T x) z<η/3
  let pick (z : Y) : X := if hp : P z then Classical.choose hp else o
  let index : Finset Y := s0.filter P
  have hpick (z : Y) (hz : P z) : dist o (pick z)<T ∧ dist (f T (pick z)) z<η/3 := by
    have heq : pick z=Classical.choose hz := by simp [pick,hz]
    rw [heq]
    exact Classical.choose_spec hz
  refine ⟨index.image pick,?_,?_,?_⟩
  · exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact (hpick v (Finset.mem_filter.mp hv).2).1
  · intro x hx
    have hfx := hscover (hbound T hT x hx)
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hfx
    obtain ⟨hzs,hxz⟩ := Set.mem_iUnion.mp hz
    have hnear : dist (f T x) z<η/3 := hxz
    have hzP : P z := ⟨x,hx,hnear⟩
    have hzindex : z∈index := Finset.mem_filter.mpr ⟨by simpa only [s0,Set.Finite.mem_toFinset] using hzs,hzP⟩
    refine ⟨pick z,Finset.mem_image.mpr ⟨z,hzindex,rfl⟩,?_⟩
    obtain ⟨hinside,hclose⟩ := hpick z hzP
    apply hcontrol T hT x (pick z) hx hinside
    have ht := dist_triangle (f T x) z (f T (pick z))
    rw [dist_comm z] at ht
    linarith only [ht,hnear,hclose,hη]

#print axioms uniform_origin_covers_of_compact_coordinates
end
end RicciVerification.Geometry