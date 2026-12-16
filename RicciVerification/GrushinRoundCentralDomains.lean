module

public import RicciVerification.GrushinRoundCentralConjugacy

/-! Nested ACTUAL closed and open central exhaustion domains on all R3.
The open domains cover every point; a closed domain lies in the next open
one. Every pair of ambient points has one common valid index. No selector
continuity, target embedding or quantitative metric conclusion is used. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 def roundCentralClosedDomain (n : ℕ) : Set UnitSpace :=
    {q | (roundCentralSource^[n]) q∈roundSolidCylinder}

 def roundCentralOpenDomain (n : ℕ) : Set UnitSpace :=
    {q | (roundCentralSource^[n]) q∈roundSolidOpenCylinder}

 theorem roundSolidCylinder_isClosed : IsClosed roundSolidCylinder := by
  exact (isClosed_le continuous_crossCoordinates.norm continuous_const).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))

 theorem roundCentralClosedDomain_isClosed (n : ℕ) : IsClosed (roundCentralClosedDomain n) :=
    roundSolidCylinder_isClosed.preimage (continuous_roundCentralSource_iterate n)

 theorem roundCentralOpenDomain_isOpen (n : ℕ) : IsOpen (roundCentralOpenDomain n) :=
    roundSolidOpenCylinder_isOpen.preimage (continuous_roundCentralSource_iterate n)

 theorem roundCentralOpenDomain_subset_closed (n : ℕ) : roundCentralOpenDomain n⊆roundCentralClosedDomain n := by
  intro q hq
  exact roundSolidOpenCylinder_subset_solid hq

 theorem roundCentralClosedDomain_subset_next_open (n : ℕ) :
    roundCentralClosedDomain n⊆roundCentralOpenDomain (n+1) := by
  intro q hq
  change (roundCentralSource^[n+1]) q∈roundSolidOpenCylinder
  rw [Function.iterate_succ_apply']
  exact roundCentralSource_mapsTo_open hq

 theorem roundCentralClosedDomain_subset_succ (n : ℕ) :
    roundCentralClosedDomain n⊆roundCentralClosedDomain (n+1) :=
    (roundCentralClosedDomain_subset_next_open n).trans (roundCentralOpenDomain_subset_closed (n+1))

 theorem roundCentralClosedDomain_monotone : Monotone roundCentralClosedDomain :=
    monotone_nat_of_le_succ roundCentralClosedDomain_subset_succ

 theorem roundCentralOpenDomain_monotone : Monotone roundCentralOpenDomain :=
    monotone_nat_of_le_succ (fun n => (roundCentralOpenDomain_subset_closed n).trans (roundCentralClosedDomain_subset_next_open n))

 theorem roundCentralOpenDomain_cover : ⋃n : ℕ,roundCentralOpenDomain n=univ := by
  apply Set.iUnion_eq_univ_iff.mpr
  intro q
  exact roundCentralSource_exists_iterate_open q

 theorem roundCentralClosedDomain_cover : ⋃n : ℕ,roundCentralClosedDomain n=univ := by
  apply Set.iUnion_eq_univ_iff.mpr
  intro q
  obtain ⟨n,hn⟩ := roundCentralSource_exists_iterate_open q
  exact ⟨n,roundCentralOpenDomain_subset_closed n hn⟩

 theorem roundCentralClosedDomain_pair (q p : UnitSpace) :
    ∃n : ℕ,q∈roundCentralClosedDomain n ∧ p∈roundCentralClosedDomain n := by
  obtain ⟨n,hn⟩ := roundCentralSource_exists_iterate_open q
  obtain ⟨m,hm⟩ := roundCentralSource_exists_iterate_open p
  exact ⟨max n m,roundCentralClosedDomain_monotone (le_max_left _ _) (roundCentralOpenDomain_subset_closed n hn),
    roundCentralClosedDomain_monotone (le_max_right _ _) (roundCentralOpenDomain_subset_closed m hm)⟩

 theorem roundCentralClosedDomain_zero : roundCentralClosedDomain 0=roundSolidCylinder := rfl

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.roundCentralClosedDomain
#print axioms RicciVerification.Grushin.Wu.roundCentralOpenDomain
#print axioms RicciVerification.Grushin.Wu.roundSolidCylinder_isClosed
#print axioms RicciVerification.Grushin.Wu.roundCentralClosedDomain_isClosed
#print axioms RicciVerification.Grushin.Wu.roundCentralOpenDomain_isOpen
#print axioms RicciVerification.Grushin.Wu.roundCentralOpenDomain_subset_closed
#print axioms RicciVerification.Grushin.Wu.roundCentralClosedDomain_subset_next_open
#print axioms RicciVerification.Grushin.Wu.roundCentralClosedDomain_subset_succ
#print axioms RicciVerification.Grushin.Wu.roundCentralClosedDomain_monotone
#print axioms RicciVerification.Grushin.Wu.roundCentralOpenDomain_monotone
#print axioms RicciVerification.Grushin.Wu.roundCentralOpenDomain_cover
#print axioms RicciVerification.Grushin.Wu.roundCentralClosedDomain_cover
#print axioms RicciVerification.Grushin.Wu.roundCentralClosedDomain_pair
#print axioms RicciVerification.Grushin.Wu.roundCentralClosedDomain_zero
