module

public import RicciVerification.GrushinCurveCells

/-! The genuine graph-directed 49/7 source-curve contraction.
Continuous pieces are pasted on the actual closed time cells; endpoint
matching and parent containment are proved. The complete-state contraction
then constructs its actual unique fixed curve family. Metric snowflake
bounds and a positive-half-plane embedding are not assumed or asserted. -/
@[expose] public section
noncomputable section
open Set Topology
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem curveChild_consecutive_seam (k : CurveKind) {i j : Fin 49} (hji : j.val=i.val+1) :
    curveChild k i (curveEndpoint (curveChildKind k i))=curveChild k j 0 := by
  have hi : i.val<48 := by omega
  let n : Fin 48 := ⟨i.val,hi⟩
  have hni : n.castSucc=i := Fin.ext rfl
  have hnj : n.succ=j := Fin.ext (by dsimp [n]; omega)
  simpa only [hni,hnj] using curveChild_endpoint_seam k n

def curveOperatorPiece (γ : CurveFamily) (k : CurveKind) (j : Fin 49) : C(curveBand j,UnitSpace) :=
  ⟨fun t => curveChild k j (γ.val (curveChildKind k j) (curveBandTime j t)),
    (curveChild_continuous k j).comp ((γ.val (curveChildKind k j)).continuous.comp
      (continuous_curveBandTime j))⟩

private theorem curveOperatorPiece_adjacent (γ : CurveFamily) (k : CurveKind) {i j : Fin 49}
    (hji : j.val=i.val+1) (t : CurveTime) (hi : t∈curveBand i) (hj : t∈curveBand j)
    (ht : 49*(t : ℝ)=(i.val : ℝ)+1) :
    curveOperatorPiece γ k i ⟨t,hi⟩=curveOperatorPiece γ k j ⟨t,hj⟩ := by
  have htj : 49*(t : ℝ)=(j.val : ℝ) := by rw [hji,Nat.cast_add,Nat.cast_one]; exact ht
  change curveChild k i (γ.val (curveChildKind k i) (curveBandTime i ⟨t,hi⟩))=
    curveChild k j (γ.val (curveChildKind k j) (curveBandTime j ⟨t,hj⟩))
  rw [curveBandTime_eq_one i ⟨t,hi⟩ ht,curveBandTime_eq_zero j ⟨t,hj⟩ htj,
    (γ.property (curveChildKind k i)).2.1,(γ.property (curveChildKind k j)).1]
  exact curveChild_consecutive_seam k hji

theorem curveOperatorPiece_compatible (γ : CurveFamily) (k : CurveKind) :
    ∀i j t (hi : t∈curveBand i) (hj : t∈curveBand j),
      curveOperatorPiece γ k i ⟨t,hi⟩=curveOperatorPiece γ k j ⟨t,hj⟩ := by
  intro i j t hi hj
  rcases lt_trichotomy i.val j.val with h | h | h
  · obtain ⟨hji,ht⟩ := curveBand_overlap h hi hj
    exact curveOperatorPiece_adjacent γ k hji t hi hj ht
  · have hij : i=j := Fin.ext h
    subst j
    rfl
  · obtain ⟨hij,ht⟩ := curveBand_overlap h hj hi
    exact (curveOperatorPiece_adjacent γ k hij t hj hi ht).symm

/-- The actual continuous 49-piece graph-directed curve operator. -/
def curveOperator (γ : CurveFamily) (k : CurveKind) : C(CurveTime,UnitSpace) :=
  finiteClosedGlue curveBand (curveOperatorPiece γ k) (curveOperatorPiece_compatible γ k)
    curveBand_cover curveBand_isClosed

theorem curveOperator_apply (γ : CurveFamily) (k : CurveKind) (j : Fin 49)
    (t : CurveTime) (ht : t∈curveBand j) :
    curveOperator γ k t=curveChild k j (γ.val (curveChildKind k j) (curveBandTime j ⟨t,ht⟩)) :=
  finiteClosedGlue_apply curveBand (curveOperatorPiece γ k) (curveOperatorPiece_compatible γ k)
    curveBand_cover curveBand_isClosed j t ht

theorem curveOperator_start (γ : CurveFamily) (k : CurveKind) : curveOperator γ k 0=0 := by
  have ht : (0 : CurveTime)∈curveBand 0 := by norm_num [curveBand]
  rw [curveOperator_apply γ k 0 0 ht,curveBandTime_eq_zero 0 ⟨0,ht⟩ (by norm_num),
    (γ.property (curveChildKind k 0)).1,curveChild_first_start]

theorem curveOperator_end (γ : CurveFamily) (k : CurveKind) : curveOperator γ k 1=curveEndpoint k := by
  have ht : (1 : CurveTime)∈curveBand 48 := by norm_num [curveBand]
  rw [curveOperator_apply γ k 48 1 ht,curveBandTime_eq_one 48 ⟨1,ht⟩ (by norm_num),
    (γ.property (curveChildKind k 48)).2.1,curveChild_last_end]

theorem curveOperator_mem_parent (γ : CurveFamily) (k : CurveKind) (t : CurveTime) :
    curveOperator γ k t∈curveParent k := by
  obtain ⟨j,hj⟩ := Set.iUnion_eq_univ_iff.1 curveBand_cover t
  rw [curveOperator_apply γ k j t hj]
  exact curveChild_mem_parent k j ((γ.property (curveChildKind k j)).2.2 _)

def curveFamilyOperator (γ : CurveFamily) : CurveFamily :=
  ⟨fun k => curveOperator γ k,fun k => ⟨curveOperator_start γ k,curveOperator_end γ k,
    curveOperator_mem_parent γ k⟩⟩

/-- Uniform complete-curve contraction with the exact geometric factor 1/7. -/
theorem curveFamilyOperator_lipschitz : LipschitzWith (1/7 : ℝ≥0) curveFamilyOperator := by
  apply LipschitzWith.of_dist_le_mul
  intro γ δ
  change dist (fun k => curveOperator γ k) (fun k => curveOperator δ k) ≤ (1/7 : ℝ)*dist γ δ
  apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ (1/7 : ℝ)*dist γ δ)).mpr
  intro k
  apply (ContinuousMap.dist_le (by positivity : (0:ℝ) ≤ (1/7 : ℝ)*dist γ δ)).mpr
  intro t
  obtain ⟨j,hj⟩ := Set.iUnion_eq_univ_iff.1 curveBand_cover t
  rw [curveOperator_apply γ k j t hj,curveOperator_apply δ k j t hj,curveChild_dist]
  have h0 := ContinuousMap.dist_apply_le_dist (f:=γ.val (curveChildKind k j))
    (g:=δ.val (curveChildKind k j)) (curveBandTime j ⟨t,hj⟩)
  have h1 := dist_le_pi_dist γ.val δ.val (curveChildKind k j)
  change dist (γ.val (curveChildKind k j)) (δ.val (curveChildKind k j)) ≤ dist γ δ at h1
  linarith

theorem curveFamilyOperator_contracting : ContractingWith (1/7 : ℝ≥0) curveFamilyOperator :=
  ⟨by norm_num,curveFamilyOperator_lipschitz⟩

/-- Actual unique continuous graph-directed source curves, constructed by the kernel-checked
complete-space contraction theorem; no snowflake metric conclusion is made here. -/
def sourceCurveLimit : CurveFamily :=
  ContractingWith.fixedPoint curveFamilyOperator curveFamilyOperator_contracting

theorem sourceCurveLimit_fixed : curveFamilyOperator sourceCurveLimit=sourceCurveLimit :=
  ContractingWith.fixedPoint_isFixedPt curveFamilyOperator_contracting

/-- Exact self-similarity on every closed source time cell, including all seams. -/
theorem sourceCurveLimit_selfsimilar (k : CurveKind) (j : Fin 49) (t : CurveTime) (ht : t∈curveBand j) :
    sourceCurveLimit.val k t=curveChild k j
      (sourceCurveLimit.val (curveChildKind k j) (curveBandTime j ⟨t,ht⟩)) := by
  have h := congrArg (fun γ : CurveFamily => γ.val k t) sourceCurveLimit_fixed
  change curveOperator sourceCurveLimit k t=sourceCurveLimit.val k t at h
  rw [curveOperator_apply sourceCurveLimit k j t ht] at h
  exact h.symm

theorem sourceCurveLimit_mem_parent (k : CurveKind) (t : CurveTime) :
    sourceCurveLimit.val k t∈curveParent k := (sourceCurveLimit.property k).2.2 t

theorem sourceCurveLimit_start (k : CurveKind) : sourceCurveLimit.val k 0=0 :=
  (sourceCurveLimit.property k).1

theorem sourceCurveLimit_end (k : CurveKind) : sourceCurveLimit.val k 1=curveEndpoint k :=
  (sourceCurveLimit.property k).2.1

end RicciVerification.Grushin.Wu
end
