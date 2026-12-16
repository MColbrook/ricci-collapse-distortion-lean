module

public import RicciVerification.GrushinRoundPairBoundaryChildren
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered

/-! A continuous path contained in a parent reaches a closed core
through the literal closure of parent minus core. The proof chooses the
least hitting parameter in a compact set. It makes no convexity claim
about the L parent and no ambient-interior assumption about the core. -/
@[expose] public section
noncomputable section
open Set Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 600000
set_option Elab.async false
namespace RicciVerification.Grushin.Wu

 theorem continuous_path_closed_first_hit (P S : Set UnitSpace) (hS : IsClosed S)
    (γ : ℝ → UnitSpace) (hγ : Continuous γ)
    (hP : ∀t∈Icc (0 : ℝ) 1,γ t∈P)
    (hstart : γ 0∈closure (P\S)) (hend : γ 1∈S) :
    ∃t∈Icc (0 : ℝ) 1,γ t∈S∩closure (P\S) := by
  by_cases hzero : γ 0∈S
  · exact ⟨0,by norm_num,hzero,hstart⟩
  let T : Set ℝ := Icc 0 1∩γ ⁻¹' S
  have hcompact : IsCompact T := isCompact_Icc.inter_right (hS.preimage hγ)
  have hnonempty : T.Nonempty := ⟨1,by norm_num [T,hend]⟩
  obtain ⟨t,ht⟩ := hcompact.exists_isLeast hnonempty
  have ht0 : 0<t := by
    have hne : (0 : ℝ)≠t := by
      intro he
      have hh := ht.1.2
      rw [←he] at hh
      exact hzero hh
    exact lt_of_le_of_ne ht.1.1.1 hne
  have hsub : γ '' Ico (0 : ℝ) t⊆P\S := by
    rintro _ ⟨u,hu,rfl⟩
    have hu1 : u≤1 := hu.2.le.trans ht.1.1.2
    refine ⟨hP u ⟨hu.1,hu1⟩,?_⟩
    intro hs
    have hut : u∈T := ⟨⟨hu.1,hu1⟩,hs⟩
    exact (not_le_of_gt hu.2) (ht.2 hut)
  have hcl : t∈closure (Ico (0 : ℝ) t) := by
    rw [closure_Ico (ne_of_lt ht0)]
    exact ⟨ht0.le,le_rfl⟩
  exact ⟨t,ht.1.1,ht.1.2,closure_mono hsub (mem_closure_image hγ.continuousAt hcl)⟩

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.continuous_path_closed_first_hit
