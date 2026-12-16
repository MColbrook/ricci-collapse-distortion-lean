module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! Pointwise bounded approximate isometries into a proper target have a
simultaneous isometric ultrafilter limit. The compact product proof adapts the source of
TauCeti.exists_isometric_ultrafilter_limit (Axel Delaval,
Zhiyuan Zhang and Leheng Chen,2026,Apache2), replacing a globally compact
target by a separate compact closed ball for each source point.
This lemma constructs an isometric map; injectivity follows for a metric
source. Surjectivity needs coverage. -/
@[expose] public section
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace RicciVerification.Geometry
noncomputable section

 theorem exists_pointwise_bounded_isometric_limit {A B ι : Type*}
    [PseudoMetricSpace A] [MetricSpace B] [ProperSpace B]
    {l : Filter ι} [l.NeBot] (f : ι → A → B) (o : B) (R : A → ℝ)
    (hbound : ∀i x,dist o (f i x)≤R x)
    (hdist : ∀x y,Tendsto (fun i => dist (f i x) (f i y)) l (𝓝 (dist x y))) :
    ∃U : Ultrafilter ι,(U : Filter ι)≤l ∧
      ∃e : A → B,Isometry e ∧ ∀x,Tendsto (fun i => f i x) (U : Filter ι) (𝓝 (e x)) := by
  let K (x : A) := Metric.closedBall o (R x)
  letI (x : A) : CompactSpace (K x) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall o (R x))
  let F (i : ι) (x : A) : K x := ⟨f i x,by
    change dist (f i x) o≤R x
    simpa only [dist_comm] using hbound i x⟩
  obtain ⟨g,_,hg⟩ :=
    (isCompact_univ : IsCompact (univ : Set (∀x : A,K x))).exists_mapClusterPt
      (f:=l) (u:=F) (by simp)
  obtain ⟨U,hU,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hg
  let e : A → B := fun x => (g x : B)
  have hpoint (x : A) : Tendsto (fun i => f i x) (U : Filter ι) (𝓝 (e x)) := by
    exact continuous_subtypeVal.continuousAt.tendsto.comp
      ((continuous_apply x).continuousAt.tendsto.comp hlim)
  refine ⟨U,hU,e,Isometry.of_dist_eq ?_,hpoint⟩
  intro x y
  exact tendsto_nhds_unique ((hpoint x).dist (hpoint y)) ((hdist x y).mono_left hU)

 theorem exists_marked_bounded_isometric_limit {A B ι : Type*}
    [PseudoMetricSpace A] [MetricSpace B] [ProperSpace B]
    {l : Filter ι} [l.NeBot] (f : ι → A → B) (a : A) (b : B) (R : A → ℝ)
    (hmark : ∀i,f i a=b) (hbound : ∀i x,dist b (f i x)≤R x)
    (hdist : ∀x y,Tendsto (fun i => dist (f i x) (f i y)) l (𝓝 (dist x y))) :
    ∃U : Ultrafilter ι,(U : Filter ι)≤l ∧
      ∃e : A → B,Isometry e ∧ e a=b ∧
        ∀x,Tendsto (fun i => f i x) (U : Filter ι) (𝓝 (e x)) := by
  obtain ⟨U,hU,e,he,hpoint⟩ := exists_pointwise_bounded_isometric_limit f b R hbound hdist
  have hconst : Tendsto (fun i => f i a) (U : Filter ι) (𝓝 b) := by
    simpa only [hmark] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => b) (U : Filter ι) (𝓝 b))
  exact ⟨U,hU,e,he,tendsto_nhds_unique (hpoint a) hconst,hpoint⟩

end
end RicciVerification.Geometry

#print axioms RicciVerification.Geometry.exists_pointwise_bounded_isometric_limit
#print axioms RicciVerification.Geometry.exists_marked_bounded_isometric_limit
