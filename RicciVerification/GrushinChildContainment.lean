module

public import RicciVerification.GrushinChildAxes

/-! Actual core-centreline containment and strict containment of middle child blocks.
Every unit reference arc lies in its genuine source block; its actual affine
image is therefore in its associated child. Kernel-reduced strict integer
bounds put every nonendpoint child in the interior of the literal parent. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

theorem scaledIntegerBox_convex (d : ℝ) (B : IntegerBox) : Convex ℝ (scaledIntegerBox d B) := by
  intro x hx y hy a b ha hb hab k
  simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Set.mem_Icc] using
    (convex_Icc ((B.lower k : ℝ)/d) ((B.upper k : ℝ)/d)) (hx k) (hy k) ha hb hab

/-- The actual two-half source arc is contained in its actual I or L block. -/
theorem unitReferenceArc_subset (straight : Prop) [Decidable straight] :
    unitReferenceArc straight⊆if straight then iBlock else lBlock := by
  by_cases h : straight
  · simp only [unitReferenceArc,h,ite_true]
    rw [iBlock_eq_scaledIntegerBox]
    apply union_subset
    · apply (scaledIntegerBox_convex 2 iSourceBox).segment_subset
      all_goals intro k; fin_cases k <;> norm_num [scaledIntegerBox,iSourceBox,corePoint,gridCoord]
    · apply (scaledIntegerBox_convex 2 iSourceBox).segment_subset
      all_goals intro k; fin_cases k <;> norm_num [scaledIntegerBox,iSourceBox,corePoint,gridCoord]
  · simp only [unitReferenceArc,h,ite_false]
    rw [lBlock_eq_scaledIntegerBoxes]
    apply union_subset
    · apply Set.Subset.trans _ subset_union_left
      apply (scaledIntegerBox_convex 2 lSourceBox0).segment_subset
      all_goals intro k; fin_cases k <;> norm_num [scaledIntegerBox,lSourceBox0,corePoint,gridCoord]
    · apply Set.Subset.trans _ subset_union_right
      apply (scaledIntegerBox_convex 2 lSourceBox1).segment_subset
      all_goals intro k; fin_cases k <;> norm_num [scaledIntegerBox,lSourceBox1,corePoint,gridCoord]

theorem iUnitArc_subset_child (j : Fin 49) : unitArc iCoreVertices j⊆iChildBlock j := by
  rw [←iChildMap_reference_arc]
  exact Set.image_mono (unitReferenceArc_subset (UnitStraight iCoreVertices j))

theorem lUnitArc_subset_child (j : Fin 49) : unitArc lCoreVertices j⊆lChildBlock j := by
  rw [←lChildMap_reference_arc]
  exact Set.image_mono (unitReferenceArc_subset (UnitStraight lCoreVertices j))

def IntegerBox.StrictSubset (a b : IntegerBox) : Prop :=
  ∀k : Fin 3,b.lower k<a.lower k ∧ a.upper k<b.upper k

instance (a b : IntegerBox) : Decidable (a.StrictSubset b) :=
  inferInstanceAs (Decidable (∀k : Fin 3,_ ∧ _))

def openScaledIntegerBox (d : ℝ) (B : IntegerBox) : Set UnitSpace :=
  {q | ∀k : Fin 3,(B.lower k : ℝ)/d<q k ∧ q k<(B.upper k : ℝ)/d}

theorem openScaledIntegerBox_isOpen (d : ℝ) (B : IntegerBox) : IsOpen (openScaledIntegerBox d B) := by
  simpa only [openScaledIntegerBox,Set.ofPred_forall,Set.ofPred_and] using
    isOpen_iInter_of_finite (fun k : Fin 3 =>
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k)).inter
        (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k) continuous_const))

theorem IntegerBox.actual_strict_subset {a b : IntegerBox} (h : a.StrictSubset b)
    {d : ℝ} (hd : 0<d) : scaledIntegerBox d a⊆interior (scaledIntegerBox d b) := by
  have hopen : openScaledIntegerBox d b⊆interior (scaledIntegerBox d b) :=
    (openScaledIntegerBox_isOpen d b).subset_interior_iff.2 (fun _ hq k => ⟨(hq k).1.le,(hq k).2.le⟩)
  apply Set.Subset.trans _ hopen
  intro q hq k
  have hlo : (b.lower k : ℝ)<(a.lower k : ℝ) := by exact_mod_cast (h k).1
  have hhi : (a.upper k : ℝ)<(b.upper k : ℝ) := by exact_mod_cast (h k).2
  exact ⟨(div_lt_div_of_pos_right hlo hd).trans_le (hq k).1,
    (hq k).2.trans_lt (div_lt_div_of_pos_right hhi hd)⟩

/-- Every nonendpoint source child has strict actual parent bounds. -/
theorem source_middle_child_strict :
    (∀j : Fin 49,0<j.val → j.val<48 → ∀k : Fin 2,(iChildBox j k).StrictSubset iParentBox) ∧
    (∀j : Fin 49,0<j.val → j.val<48 → ∀k : Fin 2,(lChildBox j k).StrictSubset lParentBox0 ∨
      (lChildBox j k).StrictSubset lParentBox1) := by decide

theorem iChildBlock_subset_interior (j : Fin 49) (hj0 : 0<j.val) (hj1 : j.val<48) :
    iChildBlock j⊆interior iBlock := by
  rw [iChildBlock_eq_boxes,iBlock_eq_parentBox]
  exact union_subset
    (IntegerBox.actual_strict_subset (source_middle_child_strict.1 j hj0 hj1 0) (by norm_num))
    (IntegerBox.actual_strict_subset (source_middle_child_strict.1 j hj0 hj1 1) (by norm_num))

theorem lChildBlock_subset_interior (j : Fin 49) (hj0 : 0<j.val) (hj1 : j.val<48) :
    lChildBlock j⊆interior lBlock := by
  rw [lChildBlock_eq_boxes,lBlock_eq_parentBoxes]
  have hs0 : interior (scaledIntegerBox 14 lParentBox0)⊆
      interior (scaledIntegerBox 14 lParentBox0∪scaledIntegerBox 14 lParentBox1) := interior_mono subset_union_left
  have hs1 : interior (scaledIntegerBox 14 lParentBox1)⊆
      interior (scaledIntegerBox 14 lParentBox0∪scaledIntegerBox 14 lParentBox1) := interior_mono subset_union_right
  apply union_subset
  · rcases source_middle_child_strict.2 j hj0 hj1 0 with h | h
    · exact (IntegerBox.actual_strict_subset h (by norm_num)).trans hs0
    · exact (IntegerBox.actual_strict_subset h (by norm_num)).trans hs1
  · rcases source_middle_child_strict.2 j hj0 hj1 1 with h | h
    · exact (IntegerBox.actual_strict_subset h (by norm_num)).trans hs0
    · exact (IntegerBox.actual_strict_subset h (by norm_num)).trans hs1

end RicciVerification.Grushin.Wu
end
