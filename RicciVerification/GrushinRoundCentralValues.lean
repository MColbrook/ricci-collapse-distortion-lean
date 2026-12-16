module

public import RicciVerification.GrushinRoundCentralDomains

/-! Valid-domain central extension values use the ACTUAL target inverse
iterations and the actual solid limit at a proved admissible source point.
Consecutive compatibility follows actual conjugacy. All larger-index and
arbitrary-index compatibility then follows, without any continuous selector. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundCentralValue (n : ℕ) (q : roundCentralClosedDomain n) : UnitSpace :=
    ((roundCentralTarget.symm : UnitSpace→ UnitSpace)^[n])
      (roundSolidLimit false ⟨(roundCentralSource^[n]) (q : UnitSpace),q.property⟩)

 theorem continuous_roundCentralValue (n : ℕ) : Continuous (roundCentralValue n) := by
  have hs : Continuous (fun q : roundCentralClosedDomain n => (roundCentralSource^[n]) (q : UnitSpace)) :=
    (continuous_roundCentralSource_iterate n).comp continuous_subtype_val
  have hl : Continuous (fun q : roundCentralClosedDomain n =>
      (⟨(roundCentralSource^[n]) (q : UnitSpace),q.property⟩ : roundSolidCylinder)) := hs.subtype_mk _
  exact (continuous_roundCentralTarget_inverse_iterate n).comp ((continuous_roundSolidLimit false).comp hl)

 theorem roundSolidLimit_central_domain_step (n : ℕ) (q : UnitSpace) (hq : q∈roundCentralClosedDomain n) :
    roundSolidLimit false ⟨(roundCentralSource^[n+1]) q,roundCentralClosedDomain_subset_succ n hq⟩=
      roundCentralTarget (roundSolidLimit false ⟨(roundCentralSource^[n]) q,hq⟩) := by
  have he : roundSolidSourceChild (24 : Fin 49) ⟨(roundCentralSource^[n]) q,hq⟩=
      (⟨(roundCentralSource^[n+1]) q,roundCentralClosedDomain_subset_succ n hq⟩ : roundSolidCylinder) := by
    apply Subtype.ext
    change roundCentralSource ((roundCentralSource^[n]) q)=(roundCentralSource^[n+1]) q
    rw [Function.iterate_succ_apply']
  have hf := roundSolidLimit_central (⟨(roundCentralSource^[n]) q,hq⟩ : roundSolidCylinder)
  rw [he] at hf
  exact hf

 theorem roundCentralValue_succ (n : ℕ) (q : UnitSpace) (hq : q∈roundCentralClosedDomain n) :
    roundCentralValue (n+1) ⟨q,roundCentralClosedDomain_subset_succ n hq⟩=roundCentralValue n ⟨q,hq⟩ := by
  unfold roundCentralValue
  rw [roundSolidLimit_central_domain_step,roundCentralTarget_inverse_iterate_succ]

 theorem roundCentralValue_extension (n m : ℕ) (hnm : n≤m) (q : UnitSpace) (hq : q∈roundCentralClosedDomain n) :
    roundCentralValue m ⟨q,roundCentralClosedDomain_monotone hnm hq⟩=roundCentralValue n ⟨q,hq⟩ := by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
      calc
        _ = roundCentralValue m ⟨q,roundCentralClosedDomain_monotone hnm hq⟩ :=
          roundCentralValue_succ m q (roundCentralClosedDomain_monotone hnm hq)
        _ = _ := ih

 theorem roundCentralValue_compatible (n m : ℕ) (q : UnitSpace)
    (hn : q∈roundCentralClosedDomain n) (hm : q∈roundCentralClosedDomain m) :
    roundCentralValue n ⟨q,hn⟩=roundCentralValue m ⟨q,hm⟩ := by
  calc
    _ = roundCentralValue (max n m) ⟨q,roundCentralClosedDomain_monotone (le_max_left _ _) hn⟩ :=
      (roundCentralValue_extension n (max n m) (le_max_left _ _) q hn).symm
    _ = _ := roundCentralValue_extension m (max n m) (le_max_right _ _) q hm

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCentralValue
#print axioms RicciVerification.Grushin.Wu.continuous_roundCentralValue
#print axioms RicciVerification.Grushin.Wu.roundSolidLimit_central_domain_step
#print axioms RicciVerification.Grushin.Wu.roundCentralValue_succ
#print axioms RicciVerification.Grushin.Wu.roundCentralValue_extension
#print axioms RicciVerification.Grushin.Wu.roundCentralValue_compatible
