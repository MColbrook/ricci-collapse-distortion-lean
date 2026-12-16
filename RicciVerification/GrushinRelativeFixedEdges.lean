module

public import RicciVerification.GrushinRelativePolygon

/-! Relative quantitative maps fixing any prescribed unchanged polygon edges.
This retains exact edge parametrizations from the checked canonical push;
finite core maps may therefore fix both closing anchor segments pointwise.
No regular tube or infinite Grushin construction is asserted. -/
@[expose] public section
noncomputable section
open Set Function AffineMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

/-- The actual map of a delta move fixes all specified unchanged edges,
in addition to the complement of the inner support box. -/
theorem relative_delta_boundary_fixedSet {n : ℕ} {p : Polygon ThreeSpace n}
    {i : Fin n} {c : ThreeSpace} (hp : p.IsSimple ℝ) (h : p.IsDeltaMove ℝ i c)
    (ha : p i∈coreOpenBox) (hb : p (finRotate n i)∈coreOpenBox)
    (hc : c∈coreOpenBox) {F : Set ThreeSpace}
    (hF : ∀x∈F,∃k : Fin n,k≠i ∧ x∈p.edgeSet ℝ k) :
    HasRelativeRealization (coreOpenBox \ F) (p.boundary ℝ)
      ((p.insertVertex i c).boundary ℝ) := by
  obtain ⟨T,C,hC,hCb,hfix,hT⟩ := core_delta_relative hp h ha hb hc
  refine ⟨T,C,hC,hCb,?_,?_⟩
  · intro x hx
    by_cases hxU : x∈coreOpenBox
    · have hxF : x∈F := by
        by_contra hn
        exact hx ⟨hxU,hn⟩
      obtain ⟨k,hk,s,hs,rfl⟩ := hF x hxF
      have he := hT (i.succ.succAbove k) s hs
      rw [Polygon.edgePath_insertVertex_succAbove _ _ _ hk,
        Polygon.edgePath_insertVertex_succAbove _ _ _ hk] at he
      exact he
    · exact hfix x hxU
  · have hmid : midpoint ℝ (p i) (p (finRotate n i))=p.edgePath ℝ i 2⁻¹ := by
      rw [midpoint,invOf_eq_inv,Polygon.edgePath]
    have hbdry : p.boundary ℝ=
        (p.insertVertex i (midpoint ℝ (p i) (p (finRotate n i)))).boundary ℝ := by
      rw [hmid,Polygon.boundary_insertVertex_edgePath p i ⟨by norm_num,by norm_num⟩]
    have hcomp : T ∘
        (p.insertVertex i (midpoint ℝ (p i) (p (finRotate n i)))).boundaryParam=
          (p.insertVertex i c).boundaryParam := by
      funext t
      rw [Function.comp_apply,Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
        Polygon.boundaryParam_eq_edgePath_edgeIndexAt]
      exact hT _ _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    rw [hbdry,←Polygon.range_boundaryParam,←Set.range_comp,hcomp,Polygon.range_boundaryParam]

/-- A relative realization fixing F takes exactly the part outside F onto
the corresponding part outside F. -/
theorem HasRelativeRealization.diff_fixed {U A B F : Set ThreeSpace}
    (h : HasRelativeRealization (U \ F) A B) :
    HasRelativeRealization (U \ F) (A \ F) (B \ F) := by
  obtain ⟨T,C,hC,hCb,hfix,hT⟩ := h
  refine ⟨T,C,hC,hCb,hfix,?_⟩
  have hfixed : ∀x∈F,T x=x := fun x hx => hfix x (fun h => h.2 hx)
  have hTF : T '' F=F := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [hfixed y hy] using hy
    · intro hx
      exact ⟨x,hx,hfixed x hx⟩
  rw [Set.image_sdiff T.injective,hT,hTF]

end RicciVerification.Grushin.Wu
end
