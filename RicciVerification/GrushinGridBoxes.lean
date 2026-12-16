module

public import RicciVerification.GrushinUnitFrames
public import RicciVerification.GrushinBlocks

/-! Exact rational boxes and genuine Euclidean images under the source similarities.
Integer bounds have explicit scale 2 (source blocks) or 14 (unit child blocks).
Containment and separation certificates are lifted to actual R^3 subsets.
This module supplies exact geometry, not an assumed regular-neighbourhood map. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu

structure IntegerBox where
  lower : Fin 3→ℤ
  upper : Fin 3→ℤ

/-- The actual closed box with the explicitly named denominator. -/
def scaledIntegerBox (d : ℝ) (b : IntegerBox) : Set UnitSpace :=
  {q | ∀k : Fin 3,(b.lower k : ℝ)/d≤q k ∧ q k≤(b.upper k : ℝ)/d}

def IntegerBox.Subset (a b : IntegerBox) : Prop :=
  ∀k : Fin 3,b.lower k≤a.lower k ∧ a.upper k≤b.upper k

instance (a b : IntegerBox) : Decidable (a.Subset b) :=
  inferInstanceAs (Decidable (∀k : Fin 3,_ ∧ _))

def IntegerBox.Separated (a b : IntegerBox) : Prop :=
  ∃k : Fin 3,a.upper k<b.lower k ∨ b.upper k<a.lower k

instance (a b : IntegerBox) : Decidable (a.Separated b) :=
  inferInstanceAs (Decidable (∃k : Fin 3,_ ∨ _))

theorem IntegerBox.actual_subset {a b : IntegerBox} (h : a.Subset b)
    {d : ℝ} (hd : 0<d) : scaledIntegerBox d a⊆scaledIntegerBox d b := by
  intro q hq k
  have hlo : (b.lower k : ℝ)≤(a.lower k : ℝ) := by exact_mod_cast (h k).1
  have hhi : (a.upper k : ℝ)≤(b.upper k : ℝ) := by exact_mod_cast (h k).2
  exact ⟨(div_le_div_of_nonneg_right hlo hd.le).trans (hq k).1,
    (hq k).2.trans (div_le_div_of_nonneg_right hhi hd.le)⟩

theorem IntegerBox.actual_disjoint {a b : IntegerBox} (h : a.Separated b)
    {d : ℝ} (hd : 0<d) : Disjoint (scaledIntegerBox d a) (scaledIntegerBox d b) := by
  apply Set.disjoint_left.2
  intro q ha hb
  obtain ⟨k,h | h⟩ := h
  · have hh : (a.upper k : ℝ)<(b.lower k : ℝ) := by exact_mod_cast h
    have hl := div_lt_div_of_pos_right hh hd
    exact (not_lt_of_ge ((hb k).1.trans (ha k).2)) hl
  · have hh : (b.upper k : ℝ)<(a.lower k : ℝ) := by exact_mod_cast h
    have hl := div_lt_div_of_pos_right hh hd
    exact (not_lt_of_ge ((ha k).1.trans (hb k).2)) hl

/-- The exact doubled integer bounds of Q_I. -/
def iSourceBox : IntegerBox := ⟨![-6,-6,0],![6,6,14]⟩

/-- The first rectangular component of the literal Q_L. -/
def lSourceBox0 : IntegerBox := ⟨![-6,-6,0],![6,6,13]⟩

/-- The second rectangular component of the literal Q_L. -/
def lSourceBox1 : IntegerBox := ⟨![-6,-6,1],![6,7,13]⟩

private theorem forall_fin3_iff (P : Fin 3→Prop) :
    (∀k,P k)↔P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ k
    fin_cases k <;> assumption

theorem iBlock_eq_scaledIntegerBox : iBlock=scaledIntegerBox 2 iSourceBox := by
  ext q
  norm_num [iBlock,scaledIntegerBox,iSourceBox,forall_fin3_iff]

theorem lBlock_eq_scaledIntegerBoxes :
    lBlock=scaledIntegerBox 2 lSourceBox0∪scaledIntegerBox 2 lSourceBox1 := by
  ext q
  norm_num [lBlock,scaledIntegerBox,lSourceBox0,lSourceBox1,forall_fin3_iff]

/-- The exact transformed integer bounds under a signed 1/7 source similarity. -/
def transformedSourceBox (origin : GridPoint) (p : Fin 3≃Fin 3) (neg : Fin 3→Bool)
    (b : IntegerBox) : IntegerBox where
  lower r := 7*gridCoord origin r+
    if neg (p.symm r) then -b.upper (p.symm r) else b.lower (p.symm r)
  upper r := 7*gridCoord origin r+
    if neg (p.symm r) then -b.lower (p.symm r) else b.upper (p.symm r)

/-- Actual coordinate evaluation of the Euclidean source similarity. -/
theorem unitSimilarity_apply_perm (origin : GridPoint) (p : Fin 3≃Fin 3) (neg : Fin 3→Bool)
    (q : UnitSpace) (k : Fin 3) :
    unitSimilarity origin (signedAxisIsometry p neg) q (p k)=
      (gridCoord origin (p k) : ℝ)/2+(1/7)*(if neg k then -q k else q k) := by
  simp only [unitSimilarity,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    corePoint_apply,signedAxisIsometry_apply_perm]

/-- The source similarity takes exactly the source rational box onto the
computed child rational box, with the required scale changed from 2 to 14. -/
theorem unitSimilarity_image_box (origin : GridPoint) (p : Fin 3≃Fin 3) (neg : Fin 3→Bool)
    (b : IntegerBox) :
    unitSimilarity origin (signedAxisIsometry p neg) '' scaledIntegerBox 2 b=
      scaledIntegerBox 14 (transformedSourceBox origin p neg b) := by
  ext q
  constructor
  · rintro ⟨v,hv,rfl⟩ r
    obtain ⟨k,rfl⟩ := p.surjective r
    rw [unitSimilarity_apply_perm]
    have hk := hv k
    dsimp only [transformedSourceBox]
    simp only [p.symm_apply_apply]
    cases hn : neg k <;> simp only [hn,Bool.false_eq_true,if_false,if_true]
    all_goals push_cast
    all_goals constructor <;> linarith [hk.1,hk.2]
  · intro hq
    let H := unitSimilarityHomeomorph origin (signedAxisIsometry p neg)
    let v := H.symm q
    have hmap : unitSimilarity origin (signedAxisIsometry p neg) v=q := H.apply_symm_apply q
    refine ⟨v,?_,hmap⟩
    intro k
    have hk := hq (p k)
    have he := congrArg (fun z : UnitSpace => z (p k)) hmap
    rw [unitSimilarity_apply_perm] at he
    dsimp only [transformedSourceBox] at hk
    simp only [p.symm_apply_apply] at hk
    cases hn : neg k <;> simp only [hn,Bool.false_eq_true,if_false,if_true] at hk he
    all_goals push_cast at hk
    all_goals constructor <;> linarith [hk.1,hk.2]

end RicciVerification.Grushin.Wu
end
