module

public import RicciVerification.GrushinRelativeFixedEdges

/-! Extract the genuine initial open arc of a simple closed polygon.
The last two actual edges close the arc through an auxiliary anchor. They
meet the initial arc only at its endpoints, by canonical polygon simplicity.
Consequently a map fixing those edges transports the actual initial arc,
not merely the auxiliary closed curve. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The union of the first n+1 genuine edges, before the two closing edges. -/
def initialPolygonArc {n : ℕ} (p : Polygon V (n+3)) : Set V :=
  {x | ∃i : Fin (n+3), i.val<n+1 ∧ x∈p.edgeSet ℝ i}

/-- The final two actual edges, passing through the closing anchor. -/
def polygonClosingEdges {n : ℕ} (p : Polygon V (n+3)) : Set V :=
  p.edgeSet ℝ ⟨n+1,by omega⟩ ∪ p.edgeSet ℝ ⟨n+2,by omega⟩

/-- Simplicity identifies the actual initial arc with the closed boundary
minus its closing edges, together with the two retained endpoints. -/
theorem initialPolygonArc_eq_diff_union {n : ℕ} {p : Polygon V (n+3)}
    (hp : p.IsSimple ℝ) :
    initialPolygonArc p=(p.boundary ℝ \ polygonClosingEdges p) ∪
      {p 0,p ⟨n+1,by omega⟩} := by
  let b : Fin (n+3) := ⟨n+1,by omega⟩
  let l : Fin (n+3) := ⟨n+2,by omega⟩
  have rotb : finRotate (n+3) b=l := by
    simpa only [b,l] using (finRotate_of_lt (by omega : n+1<n+2))
  have rotl : finRotate (n+3) l=0 := by
    simpa [l] using (finRotate_last' (n:=n+2))
  ext x
  constructor
  · rintro ⟨i,hi,hx⟩
    by_cases hxF : x∈polygonClosingEdges p
    · right
      change x=p 0 ∨ x=p b
      rcases hxF with hxF | hxF
      · have ine : i≠b := by
          intro h
          have hv := congrArg Fin.val h
          change i.val=n+1 at hv
          omega
        rcases hp.eq_vertex_of_mem_edgeSet ine hx hxF with ⟨_,he⟩ | ⟨he,_⟩
        · exact Or.inr he
        · rw [rotb] at he
          have hv := congrArg Fin.val he
          change i.val=n+2 at hv
          omega
      · have ine : i≠l := by
          intro h
          have hv := congrArg Fin.val h
          change i.val=n+2 at hv
          omega
        rcases hp.eq_vertex_of_mem_edgeSet ine hx hxF with ⟨he,_⟩ | ⟨he,hxv⟩
        · have hv := congrArg Fin.val he
          have hri : (finRotate (n+3) i).val=i.val+1 := by
            simpa only [Fin.eta,Fin.val_mk] using
              congrArg Fin.val (finRotate_of_lt (by omega : i.val<n+2))
          change n+2=(finRotate (n+3) i).val at hv
          omega
        · exact Or.inl (hxv.trans (congrArg p (he.trans rotl)))
    · left
      refine ⟨?_,hxF⟩
      simpa only [Polygon.boundary,mem_iUnion] using (⟨i,hx⟩ : ∃i,x∈p.edgeSet ℝ i)
  · rintro (⟨hx,hxF⟩ | hx)
    · obtain ⟨i,hxi⟩ : ∃i,x∈p.edgeSet ℝ i := by
        simpa only [Polygon.boundary,mem_iUnion] using hx
      refine ⟨i,?_,hxi⟩
      by_contra h
      have he : i=b ∨ i=l := by
        have : i.val=n+1 ∨ i.val=n+2 := by omega
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases he with rfl | rfl
      · exact hxF (Or.inl hxi)
      · exact hxF (Or.inr hxi)
    · simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0,by norm_num, p.apply_mem_edgeSet_self ℝ 0⟩
      · let a : Fin (n+3) := ⟨n,by omega⟩
        have rota : finRotate (n+3) a=b := by
          simpa only [a,b] using (finRotate_of_lt (by omega : n<n+2))
        refine ⟨a,by dsimp [a]; omega,?_⟩
        change p b∈p.edgeSet ℝ a
        rw [←rota]
        exact p.apply_finRotate_mem_edgeSet ℝ a

end RicciVerification.Grushin.Wu
end
