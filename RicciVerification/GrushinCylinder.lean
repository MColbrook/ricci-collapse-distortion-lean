module

public import RicciVerification.GrushinStripPieces
public import Mathlib.Topology.Compactness.Compact

/-! The genuine closed source cylinder and its 49-piece closed cover.
All interval endpoints and the anisotropic homeomorphism with the literal
source I block are explicit. This module asserts no target-tube extension. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace RicciVerification.Grushin.Wu

def parameterCylinder : Set UnitSpace :=
  {q | q 0∈Icc (-3/7 : ℝ) (3/7) ∧ q 1∈Icc (-3/7 : ℝ) (3/7) ∧
    q 2∈Icc (0 : ℝ) 49}

theorem parameterStrip_isClosed (j : Fin 49) : IsClosed (parameterStrip j) := by
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))

theorem parameterStrip_subset_cylinder (j : Fin 49) : parameterStrip j⊆parameterCylinder := by
  rintro q ⟨h0,h1,h2⟩
  refine ⟨h0,h1,?_,?_⟩
  · exact (Nat.cast_nonneg j.val).trans h2.1
  · have hj : (j.val : ℝ)+1≤49 := by exact_mod_cast j.isLt
    exact h2.2.trans hj

private theorem unit_intervals_cover (n : ℕ) (hn : 0<n) (t : ℝ) (ht : t∈Icc (0 : ℝ) n) :
    ∃j : Fin n,t∈Icc (j.val : ℝ) ((j.val : ℝ)+1) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      exact ⟨0,by simpa using ht⟩
    · by_cases ht' : t≤(n : ℝ)
      · obtain ⟨j,hj⟩ := ih (by omega) t ⟨ht.1,ht'⟩
        exact ⟨j.castSucc,by simpa only [Fin.val_castSucc] using hj⟩
      · refine ⟨Fin.last n,?_,?_⟩
        · simpa only [Fin.val_last] using (le_of_not_ge ht' : (n : ℝ)≤t)
        · simpa only [Fin.val_last,Nat.cast_add,Nat.cast_one] using ht.2

theorem parameterCylinder_cover : (⋃j : Fin 49,parameterStrip j)=parameterCylinder := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (fun j => parameterStrip_subset_cylinder j)
  · rintro q ⟨h0,h1,h2⟩
    obtain ⟨j,hj⟩ := unit_intervals_cover 49 (by omega) (q 2) h2
    exact Set.mem_iUnion.2 ⟨j,h0,h1,hj⟩

theorem parameterCylinder_isCompact : IsCompact parameterCylinder := by
  let lo : Fin 3→ℝ := ![-3/7,-3/7,0]
  let hi : Fin 3→ℝ := ![3/7,3/7,49]
  have hprod : IsCompact (Set.pi Set.univ (fun k => Icc (lo k) (hi k))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have h := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.mpr hprod
  convert h using 1
  ext q
  change (q 0∈Icc (-3/7 : ℝ) (3/7) ∧ q 1∈Icc (-3/7 : ℝ) (3/7) ∧ q 2∈Icc (0 : ℝ) 49) ↔
    ∀k : Fin 3,k∈Set.univ → q k∈Icc (lo k) (hi k)
  constructor
  · rintro ⟨h0,h1,h2⟩ k _
    fin_cases k <;> assumption
  · intro h
    exact ⟨h 0 trivial,h 1 trivial,h 2 trivial⟩

/-- Overlapping distinct source strips are consecutive, and meet only at their full face. -/
theorem parameterStrip_overlap {i j : Fin 49} (hij : i.val<j.val) {q : UnitSpace}
    (hi : q∈parameterStrip i) (hj : q∈parameterStrip j) :
    j.val=i.val+1 ∧ q 2=(i.val : ℝ)+1 := by
  have hcast : (j.val : ℝ)≤(i.val : ℝ)+1 := hj.2.2.1.trans hi.2.2.2
  have hnat : j.val ≤ i.val+1 := by exact_mod_cast hcast
  have heq : j.val=i.val+1 := by omega
  refine ⟨heq,?_⟩
  have hlo := hj.2.2.1
  rw [heq,Nat.cast_add,Nat.cast_one] at hlo
  exact le_antisymm hi.2.2.2 hlo

def cylinderToBlock (q : UnitSpace) : UnitSpace :=
  stripPoint (7*q 0) (7*q 1) (q 2/7)

def blockToCylinder (q : UnitSpace) : UnitSpace :=
  stripPoint (q 0/7) (q 1/7) (7*q 2)

def cylinderCoordinateHomeomorph : UnitSpace≃ₜUnitSpace where
  toFun := cylinderToBlock
  invFun := blockToCylinder
  left_inv q := by
    ext r
    fin_cases r <;> norm_num [cylinderToBlock,blockToCylinder,stripPoint] <;> ring
  right_inv q := by
    ext r
    fin_cases r <;> norm_num [cylinderToBlock,blockToCylinder,stripPoint] <;> ring
  continuous_toFun := by
    unfold cylinderToBlock stripPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop
  continuous_invFun := by
    unfold blockToCylinder stripPoint
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro r
    fin_cases r <;> dsimp <;> fun_prop

theorem mem_parameterCylinder_iff (q : UnitSpace) :
    q∈parameterCylinder ↔ cylinderToBlock q∈iBlock := by
  change (q 0∈Icc (-3/7 : ℝ) (3/7) ∧ q 1∈Icc (-3/7 : ℝ) (3/7) ∧ q 2∈Icc (0 : ℝ) 49) ↔
    (7*q 0∈Icc (-3 : ℝ) 3 ∧ 7*q 1∈Icc (-3 : ℝ) 3 ∧ q 2/7∈Icc (0 : ℝ) 7)
  simp only [Set.mem_Icc]
  constructor <;> rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩,⟨h4,h5⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- A genuine homeomorphism from the complete parameter cylinder onto Q_I. -/
def cylinderBlockHomeomorph : parameterCylinder≃ₜiBlock :=
  cylinderCoordinateHomeomorph.subtype mem_parameterCylinder_iff

end RicciVerification.Grushin.Wu
end
