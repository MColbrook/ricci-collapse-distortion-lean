module

public import RicciVerification.GrushinCurveOperator

/-! Actual finite addresses and quantitative geometric decay of the
constructed graph-directed source curves. The literal physical thick-core
containment and exact49/7 scale identities are proved. No global snowflake
lower bound or positive-half-plane embedding is assumed. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem curveParent_coordinate_bounds (k : CurveKind) {q : UnitSpace} (hq : q∈curveParent k) :
    q 0∈Icc (-3 : ℝ) 3 ∧ q 1∈Icc (-3 : ℝ) (7/2) ∧ q 2∈Icc (0 : ℝ) 7 := by
  by_cases hk : k=0
  · simp only [curveParent,hk,ite_true] at hq
    exact ⟨hq.1,⟨hq.2.1.1,by linarith [hq.2.1.2]⟩,hq.2.2⟩
  · simp only [curveParent,hk,ite_false] at hq
    rcases hq with hq | hq <;>
      exact ⟨hq.1,⟨hq.2.1.1,by linarith [hq.2.1.2]⟩,
        ⟨by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩⟩

theorem curveParent_dist_le (k : CurveKind) {x y : UnitSpace}
    (hx : x∈curveParent k) (hy : y∈curveParent k) : dist x y ≤ 20 := by
  have hxb := curveParent_coordinate_bounds k hx
  have hyb := curveParent_coordinate_bounds k hy
  have h0 := abs_sub_le_interval_width hxb.1 hyb.1
  have h1 := abs_sub_le_interval_width hxb.2.1 hyb.2.1
  have h2 := abs_sub_le_interval_width hxb.2.2 hyb.2.2
  linarith [dist_le_coordinate_abs_sum x y]

def curveCellTime (j : Fin 49) (t : CurveTime) : CurveTime :=
  ⟨((j.val : ℝ)+(t : ℝ))/49,by
    have hj : (j.val : ℝ) ≤ 48 := by exact_mod_cast (by omega : j.val ≤ 48)
    have hj0 := Nat.cast_nonneg (α:=ℝ) j.val
    constructor <;> linarith [t.property.1,t.property.2]⟩

theorem curveCellTime_mem_band (j : Fin 49) (t : CurveTime) : curveCellTime j t∈curveBand j := by
  change (j.val : ℝ) ≤ 49*(((j.val : ℝ)+(t : ℝ))/49) ∧
    49*(((j.val : ℝ)+(t : ℝ))/49) ≤ (j.val : ℝ)+1
  constructor <;> linarith [t.property.1,t.property.2]

theorem curveBandTime_cellTime (j : Fin 49) (t : CurveTime) :
    curveBandTime j ⟨curveCellTime j t,curveCellTime_mem_band j t⟩=t := by
  apply Subtype.ext
  change 49*(((j.val : ℝ)+(t : ℝ))/49)-(j.val : ℝ)=(t : ℝ)
  ring

/-- Exact source functional equation with an arbitrary normalized child time. -/
theorem sourceCurveLimit_cellTime (k : CurveKind) (j : Fin 49) (t : CurveTime) :
    sourceCurveLimit.val k (curveCellTime j t)=curveChild k j (sourceCurveLimit.val (curveChildKind k j) t) := by
  rw [sourceCurveLimit_selfsimilar k j _ (curveCellTime_mem_band j t),curveBandTime_cellTime]

def curveAddressKind (k : CurveKind) : List (Fin 49)→CurveKind
  | [] => k
  | j::w => curveAddressKind (curveChildKind k j) w

def curveAddressMap (k : CurveKind) : List (Fin 49)→UnitSpace→UnitSpace
  | [] => id
  | j::w => curveChild k j ∘ curveAddressMap (curveChildKind k j) w

def curveAddressTime : List (Fin 49)→CurveTime→CurveTime
  | [] => id
  | j::w => curveCellTime j ∘ curveAddressTime w

/-- Each physical address is an actual exact Euclidean similarity. -/
theorem curveAddressMap_dist (k : CurveKind) (w : List (Fin 49)) (x y : UnitSpace) :
    dist (curveAddressMap k w x) (curveAddressMap k w y)=dist x y/(7 : ℝ)^w.length := by
  induction w generalizing k with
  | nil => simp [curveAddressMap]
  | cons j w ih =>
    simp only [curveAddressMap,Function.comp_apply,curveChild_dist,ih,List.length_cons,pow_succ,div_div]

theorem curveAddressMap_mem_parent (k : CurveKind) (w : List (Fin 49)) {q : UnitSpace}
    (hq : q∈curveParent (curveAddressKind k w)) : curveAddressMap k w q∈curveParent k := by
  induction w generalizing k with
  | nil => exact hq
  | cons j w ih =>
    exact curveChild_mem_parent k j (ih (k:=curveChildKind k j) hq)

/-- Exact self-similarity at every finite physical/time address. -/
theorem sourceCurveLimit_address (k : CurveKind) (w : List (Fin 49)) (t : CurveTime) :
    sourceCurveLimit.val k (curveAddressTime w t)=curveAddressMap k w
      (sourceCurveLimit.val (curveAddressKind k w) t) := by
  induction w generalizing k with
  | nil => rfl
  | cons j w ih =>
    simp only [curveAddressTime,curveAddressMap,curveAddressKind,Function.comp_apply]
    rw [sourceCurveLimit_cellTime,ih]

theorem curveAddressTime_abs_sub (w : List (Fin 49)) (s t : CurveTime) :
    |(curveAddressTime w s : ℝ)-(curveAddressTime w t : ℝ)|=|(s : ℝ)-(t : ℝ)|/(49 : ℝ)^w.length := by
  induction w with
  | nil => simp [curveAddressTime]
  | cons j w ih =>
    change |(((j.val : ℝ)+(curveAddressTime w s : ℝ))/49)-
      (((j.val : ℝ)+(curveAddressTime w t : ℝ))/49)|=_
    rw [show (((j.val : ℝ)+(curveAddressTime w s : ℝ))/49)-
        (((j.val : ℝ)+(curveAddressTime w t : ℝ))/49)=
        ((curveAddressTime w s : ℝ)-(curveAddressTime w t : ℝ))/49 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<49),ih]
    simp only [List.length_cons,pow_succ,div_div]

/-- Uniform actual physical diameter decay along every finite address. -/
theorem sourceCurveLimit_address_dist_le (k : CurveKind) (w : List (Fin 49)) (s t : CurveTime) :
    dist (sourceCurveLimit.val k (curveAddressTime w s))
      (sourceCurveLimit.val k (curveAddressTime w t)) ≤ 20/(7 : ℝ)^w.length := by
  rw [sourceCurveLimit_address,sourceCurveLimit_address,curveAddressMap_dist]
  exact div_le_div_of_nonneg_right (curveParent_dist_le _
    (sourceCurveLimit_mem_parent _ s) (sourceCurveLimit_mem_parent _ t)) (by positivity)

def curveThickCore (k : CurveKind) : Set UnitSpace := if k=0 then iThickCore else lThickCore

theorem curveChild_mem_thick_core (k : CurveKind) (j : Fin 49) {q : UnitSpace}
    (hq : q∈curveParent (curveChildKind k j)) : curveChild k j q∈curveThickCore k := by
  by_cases hk : k=0
  · change (if k=0 then iChildMap j else lChildMap j) q∈(if k=0 then iThickCore else lThickCore)
    simp only [hk,ite_true]
    apply Set.mem_iUnion.2
    refine ⟨j,?_⟩
    have hp : q∈if UnitStraight iCoreVertices j then iBlock else lBlock := by
      by_cases h : UnitStraight iCoreVertices j <;> simpa [curveParent,curveChildKind,curveVertices,hk,h] using hq
    exact Set.mem_image_of_mem _ hp
  · change (if k=0 then iChildMap j else lChildMap j) q∈(if k=0 then iThickCore else lThickCore)
    simp only [hk,ite_false]
    apply Set.mem_iUnion.2
    refine ⟨j,?_⟩
    have hp : q∈if UnitStraight lCoreVertices j then iBlock else lBlock := by
      by_cases h : UnitStraight lCoreVertices j <;> simpa [curveParent,curveChildKind,curveVertices,hk,h] using hq
    exact Set.mem_image_of_mem _ hp

/-- The actual fixed curves lie in the whole physical49-child cores. -/
theorem sourceCurveLimit_mem_thick_core (k : CurveKind) (t : CurveTime) :
    sourceCurveLimit.val k t∈curveThickCore k := by
  obtain ⟨j,hj⟩ := Set.iUnion_eq_univ_iff.1 curveBand_cover t
  rw [sourceCurveLimit_selfsimilar k j t hj]
  exact curveChild_mem_thick_core k j (sourceCurveLimit_mem_parent _ _)

theorem sourceCurveLimit_unique (γ : CurveFamily) (hγ : curveFamilyOperator γ=γ) :
    γ=sourceCurveLimit := ContractingWith.fixedPoint_unique curveFamilyOperator_contracting hγ

end RicciVerification.Grushin.Wu
end
