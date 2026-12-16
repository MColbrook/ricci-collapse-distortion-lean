module

public import RicciVerification.GrushinBentAnnulus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

/-! A genuine nonempty complete space of paired I/L source curves.
Each path has the prescribed endpoints and stays in the corresponding
literal parent block. This is the state space for an actual graph-directed
49/7 contraction, not an assumed boundary snowflake embedding. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

abbrev CurveTime := Icc (0 : ℝ) 1
abbrev CurveKind := Fin 2
abbrev AmbientCurveFamily := CurveKind→C(CurveTime,UnitSpace)

def curveParent (k : CurveKind) : Set UnitSpace := if k=0 then iBlock else lBlock

def curveEndpoint (k : CurveKind) : UnitSpace :=
  if k=0 then stripPoint 0 0 7 else stripPoint 0 (7/2) (7/2)

def SourceCurveFamily (γ : AmbientCurveFamily) : Prop :=
  ∀k : CurveKind,(γ k) 0=0 ∧ (γ k) 1=curveEndpoint k ∧ ∀t : CurveTime,γ k t∈curveParent k

abbrev CurveFamily := {γ : AmbientCurveFamily | SourceCurveFamily γ}

theorem scaledIntegerBox_isClosed (d : ℝ) (B : IntegerBox) : IsClosed (scaledIntegerBox d B) := by
  simpa only [scaledIntegerBox,Set.preimage,Set.ofPred_forall,Set.mem_Icc] using
    isClosed_iInter (fun r : Fin 3 =>
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) r))

theorem curveParent_isClosed (k : CurveKind) : IsClosed (curveParent k) := by
  by_cases hk : k=0
  · simp only [curveParent,hk,ite_true]
    rw [iBlock_eq_parentBox]
    exact scaledIntegerBox_isClosed _ _
  · simp only [curveParent,hk,ite_false]
    rw [lBlock_eq_parentBoxes]
    exact (scaledIntegerBox_isClosed _ _).union (scaledIntegerBox_isClosed _ _)

/-- The state condition is genuinely closed in the actual uniform curve metric. -/
theorem sourceCurveFamily_isClosed : IsClosed {γ : AmbientCurveFamily | SourceCurveFamily γ} := by
  have h0 (k : CurveKind) : Continuous (fun γ : AmbientCurveFamily => γ k 0) :=
    (continuous_eval_const (0 : CurveTime)).comp (continuous_apply k)
  have h1 (k : CurveKind) : Continuous (fun γ : AmbientCurveFamily => γ k 1) :=
    (continuous_eval_const (1 : CurveTime)).comp (continuous_apply k)
  have hmaps (k : CurveKind) : IsClosed {γ : AmbientCurveFamily | ∀t : CurveTime,γ k t∈curveParent k} := by
    have h := (ContinuousMap.isClosed_setOfPred_mapsTo (curveParent_isClosed k) (Set.univ : Set CurveTime)).preimage
      (continuous_apply k : Continuous (fun γ : AmbientCurveFamily => γ k))
    simpa [MapsTo,Set.preimage] using h
  simpa only [SourceCurveFamily,Set.ofPred_forall,Set.ofPred_and] using
    isClosed_iInter (fun k : CurveKind => (isClosed_eq (h0 k) continuous_const).inter
      ((isClosed_eq (h1 k) continuous_const).inter (hmaps k)))

instance : CompleteSpace CurveFamily := sourceCurveFamily_isClosed.isComplete.completeSpace_coe

def initialStraightCurve (t : CurveTime) : UnitSpace := stripPoint 0 0 (7*(t : ℝ))

theorem continuous_initialStraightCurve : Continuous initialStraightCurve := by
  unfold initialStraightCurve stripPoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro r
  fin_cases r <;> dsimp <;> fun_prop

def initialCurveFamily (k : CurveKind) : C(CurveTime,UnitSpace) :=
  if k=0 then ⟨initialStraightCurve,continuous_initialStraightCurve⟩
  else ⟨fun t => lBend (initialStraightCurve t),continuous_lBend.comp continuous_initialStraightCurve⟩

theorem initialStraightCurve_mem (t : CurveTime) : initialStraightCurve t∈iBlock := by
  refine ⟨?_,?_,?_,?_⟩
  · change (0 : ℝ)∈Icc (-3 : ℝ) 3
    norm_num
  · change (0 : ℝ)∈Icc (-3 : ℝ) 3
    norm_num
  · change 0 ≤ 7*(t : ℝ)
    linarith [t.property.1]
  · change 7*(t : ℝ) ≤ 7
    linarith [t.property.2]

theorem initialCurveFamily_source : SourceCurveFamily initialCurveFamily := by
  intro k
  by_cases hk : k=0
  · simp only [initialCurveFamily,curveEndpoint,curveParent,hk,ite_true,ContinuousMap.coe_mk]
    refine ⟨?_,?_,initialStraightCurve_mem⟩
    · ext r
      fin_cases r <;> norm_num [initialStraightCurve,stripPoint]
    · ext r
      fin_cases r <;> norm_num [initialStraightCurve,stripPoint]
  · simp only [initialCurveFamily,curveEndpoint,curveParent,hk,ite_false,ContinuousMap.coe_mk]
    refine ⟨?_,?_,fun t => lBend_mem_lBlock (initialStraightCurve_mem t)⟩
    · ext r
      fin_cases r <;> norm_num [initialStraightCurve,stripPoint,lBend,bendY,bendZ]
    · ext r
      fin_cases r <;> norm_num [initialStraightCurve,stripPoint,lBend,bendY,bendZ]

instance : Nonempty CurveFamily := ⟨⟨initialCurveFamily,initialCurveFamily_source⟩⟩

/-- An actual point of the complete fixed-endpoint, fixed-parent state space. -/
def initialSourceCurves : CurveFamily := ⟨initialCurveFamily,initialCurveFamily_source⟩

end RicciVerification.Grushin.Wu
end
