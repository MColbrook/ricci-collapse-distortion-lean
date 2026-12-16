module

public import RicciVerification.GrushinRoundEndpointAffine
public import RicciVerification.GrushinRoundSolidCapSource

/-! Exact original finite cap values and endpoint kinds. The cap chart
retains markedCrossMap, hence the mandatory pi/4 corner rotation. Both
closed annular cap domains are covered. Filled inner cap coherence for
the actual limiting map remains a separate recursive proof. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

attribute [local irreducible] iFiniteRoundShellHomeomorph lFiniteRoundShellHomeomorph

 theorem source_l_first_endpoint_straight : UnitStraight lCoreVertices 0 := by decide

 theorem roundPrototypeStraight_endpoints (k : Bool) :
    roundPrototypeStraight k 0 ∧ roundPrototypeStraight k 48 := by
  cases k
  · simpa [roundPrototypeStraight] using
      And.intro (source_i_endpoint_affine_data 0 (Or.inl rfl)).1
        (source_i_endpoint_affine_data 48 (Or.inr rfl)).1
  · simpa [roundPrototypeStraight] using And.intro source_l_first_endpoint_straight source_l_last_endpoint_affine_data.1

 theorem lBend_joinCrossHeight_zero (x : CrossSpace) : lBend (joinCrossHeight x 0)=joinCrossHeight x 0 := by
  ext k
  fin_cases k <;> norm_num [lBend,bendY,bendZ,joinCrossHeight] <;> ring

 theorem lBend_joinCrossHeight_seven (x : CrossSpace) :
    lBend (joinCrossHeight x 7)=lBlockReflection (joinCrossHeight x 0) := by
  ext k
  fin_cases k <;> norm_num [lBend,bendY,bendZ,joinCrossHeight,lBlockReflection] <;> ring

 def roundSolidCapAnnulus (x : CrossSpace) (hr : (1/49 : ℝ)≤‖x‖) (hx : ‖x‖≤1) (top : Bool) :
    roundAnnulusCylinder :=
    ⟨(roundSolidCapPoint x hx top : UnitSpace),by
      constructor
      · rw [roundSolidCapPoint_cross]
        exact ⟨hr,hx⟩
      · exact (roundSolidCapPoint x hx top).property.2⟩

 theorem roundSolidCapAnnulus_apply (x : CrossSpace) (hr : (1/49 : ℝ)≤‖x‖) (hx : ‖x‖≤1) (top : Bool) :
    (roundSolidCapAnnulus x hr hx top : UnitSpace)=joinCrossHeight x (if top then 1 else 0) := rfl

 theorem iFiniteRoundShellHomeomorph_cap_value (x : CrossSpace) (hr : (1/49 : ℝ)≤‖x‖) (hx : ‖x‖≤1) (top : Bool) :
    (iFiniteRoundShellHomeomorph (roundSolidCapAnnulus x hr hx top) : UnitSpace)=
      joinCrossHeight (markedCrossMap x) (if top then 7 else 0) := by
  have hcap : (roundSolidCapAnnulus x hr hx top : UnitSpace) 2=0 ∨
      (roundSolidCapAnnulus x hr hx top : UnitSpace) 2=1 := by
    change (if top then 1 else 0 : ℝ)=0 ∨ (if top then 1 else 0 : ℝ)=1
    cases top <;> norm_num
  rw [iFiniteRoundShellHomeomorph_cap _ hcap]
  change joinCrossHeight (markedCrossMap x) (7*(if top then 1 else 0 : ℝ))=_
  cases top <;> norm_num

 theorem lFiniteRoundShellHomeomorph_cap_value (x : CrossSpace) (hr : (1/49 : ℝ)≤‖x‖) (hx : ‖x‖≤1) (top : Bool) :
    (lFiniteRoundShellHomeomorph (roundSolidCapAnnulus x hr hx top) : UnitSpace)=
      if top then lBlockReflection (joinCrossHeight (markedCrossMap x) 0)
      else joinCrossHeight (markedCrossMap x) 0 := by
  have hcap : (roundSolidCapAnnulus x hr hx top : UnitSpace) 2=0 ∨
      (roundSolidCapAnnulus x hr hx top : UnitSpace) 2=1 := by
    change (if top then 1 else 0 : ℝ)=0 ∨ (if top then 1 else 0 : ℝ)=1
    cases top <;> norm_num
  rw [lFiniteRoundShellHomeomorph_cap _ hcap]
  change lBend (joinCrossHeight (markedCrossMap x) (7*(if top then 1 else 0 : ℝ)))=_
  cases top
  · simpa using lBend_joinCrossHeight_zero (markedCrossMap x)
  · simpa using lBend_joinCrossHeight_seven (markedCrossMap x)

 theorem roundPrototypeShell_cap_zero (k : Bool) (x : CrossSpace)
    (hr : (1/49 : ℝ)≤‖x‖) (hx : ‖x‖≤1) :
    roundPrototypeShell k (roundSolidCapAnnulus x hr hx false)=joinCrossHeight (markedCrossMap x) 0 := by
  cases k
  · simpa [roundPrototypeShell] using iFiniteRoundShellHomeomorph_cap_value x hr hx false
  · simpa [roundPrototypeShell] using lFiniteRoundShellHomeomorph_cap_value x hr hx false

 theorem roundPrototypeShell_I_cap_one (x : CrossSpace) (hr : (1/49 : ℝ)≤‖x‖) (hx : ‖x‖≤1) :
    roundPrototypeShell false (roundSolidCapAnnulus x hr hx true)=joinCrossHeight (markedCrossMap x) 7 := by
  simpa [roundPrototypeShell] using iFiniteRoundShellHomeomorph_cap_value x hr hx true

 theorem roundPrototypeShell_L_cap_one (x : CrossSpace) (hr : (1/49 : ℝ)≤‖x‖) (hx : ‖x‖≤1) :
    roundPrototypeShell true (roundSolidCapAnnulus x hr hx true)=lBlockReflection (joinCrossHeight (markedCrossMap x) 0) := by
  simpa [roundPrototypeShell] using lFiniteRoundShellHomeomorph_cap_value x hr hx true

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_l_first_endpoint_straight
#print axioms RicciVerification.Grushin.Wu.roundPrototypeStraight_endpoints
#print axioms RicciVerification.Grushin.Wu.lBend_joinCrossHeight_zero
#print axioms RicciVerification.Grushin.Wu.lBend_joinCrossHeight_seven
#print axioms RicciVerification.Grushin.Wu.roundSolidCapAnnulus
#print axioms RicciVerification.Grushin.Wu.roundSolidCapAnnulus_apply
#print axioms RicciVerification.Grushin.Wu.iFiniteRoundShellHomeomorph_cap_value
#print axioms RicciVerification.Grushin.Wu.lFiniteRoundShellHomeomorph_cap_value
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_cap_zero
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_I_cap_one
#print axioms RicciVerification.Grushin.Wu.roundPrototypeShell_L_cap_one
