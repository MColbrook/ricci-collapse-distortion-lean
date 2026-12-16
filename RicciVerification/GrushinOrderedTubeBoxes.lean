module

public import RicciVerification.GrushinParentFaces
public import RicciVerification.GrushinDirectedHeightCost

/-! Ordered actual I-child box gaps for directed height compatibility.
All finite predicates refer to the original source boxes and reduce by
ordinary kernel decide. Horizontal gaps may point either way; a vertical
gap points from the earlier child to the later child. The lifted cost uses
the true Euclidean transverse distance. No actual glued data bound is assumed. -/
@[expose] public section
noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000
namespace RicciVerification.Grushin.Wu

def IntegerBox.OrderedSeparated (a b : IntegerBox) : Prop :=
  (∃k : Fin 2,a.upper k.castSucc<b.lower k.castSucc ∨ b.upper k.castSucc<a.lower k.castSucc) ∨
    a.upper 2<b.lower 2

instance (a b : IntegerBox) : Decidable (a.OrderedSeparated b) :=
  inferInstanceAs (Decidable ((∃k : Fin 2,_ ∨ _) ∨ _))

 theorem source_i_nonadjacent_ordered_boxes :
    ∀i j : Fin 49,i.val+1<j.val → ∀a b : Fin 2,(iChildBox i a).OrderedSeparated (iChildBox j b) := by decide

/-- Actual uniform lateral margins and positive cap gaps for all nonendpoint boxes. -/
theorem source_i_tube_box_margins :
    ∀(j : Fin 49)(a : Fin 2),
      -35≤(iChildBox j a).lower 0 ∧ (iChildBox j a).upper 0≤35 ∧
      -35≤(iChildBox j a).lower 1 ∧ (iChildBox j a).upper 1≤35 ∧
      (j≠0 → 1≤(iChildBox j a).lower 2) ∧
      (j≠48 → (iChildBox j a).upper 2≤97) := by decide

private theorem coordinate_gap {A B : ℤ} {p q : ℝ} (hAB : A<B)
    (hp : p≤(A : ℝ)/14) (hq : (B : ℝ)/14≤q) : (1/14 : ℝ)≤q-p := by
  have hAB' : A+1≤B := by omega
  have hr : (A : ℝ)+1≤(B : ℝ) := by exact_mod_cast hAB'
  linarith

 theorem IntegerBox.ordered_directed_cost_gap {a b : IntegerBox} (hab : a.OrderedSeparated b)
    {p q : UnitSpace} (hp : p∈scaledIntegerBox 14 a) (hq : q∈scaledIntegerBox 14 b) :
    (1/14 : ℝ)≤directedHeightCost q p := by
  rcases hab with ⟨k,hk⟩ | hZ
  · have hcross : |p k.castSucc-q k.castSucc|≤dist (crossCoordinates q) (crossCoordinates p) := by
      have h := PiLp.norm_apply_le (crossCoordinates q-crossCoordinates p) k
      rw [PiLp.sub_apply,Real.norm_eq_abs] at h
      have heq : crossCoordinates q k=q k.castSucc := by fin_cases k <;> rfl
      have hep : crossCoordinates p k=p k.castSucc := by fin_cases k <;> rfl
      rw [heq,hep] at h
      simpa only [dist_eq_norm,abs_sub_comm] using h
    have hgap : (1/14 : ℝ)≤|p k.castSucc-q k.castSucc| := by
      rcases hk with hk | hk
      · have h := coordinate_gap hk (hp k.castSucc).2 (hq k.castSucc).1
        have ha : q k.castSucc-p k.castSucc≤|p k.castSucc-q k.castSucc| := by
          simpa only [abs_sub_comm] using le_abs_self (q k.castSucc-p k.castSucc)
        linarith
      · have h := coordinate_gap hk (hq k.castSucc).2 (hp k.castSucc).1
        exact h.trans (le_abs_self _)
    unfold directedHeightCost
    linarith [le_max_right (q 2-p 2) 0]
  · have hgap := coordinate_gap hZ (hp 2).2 (hq 2).1
    unfold directedHeightCost
    linarith [le_max_left (q 2-p 2) 0,dist_nonneg (x:=crossCoordinates q) (y:=crossCoordinates p)]

/-- Every actual nonadjacent later/earlier ordered pair pays a fixed directed gap. -/
theorem iChildBlock_ordered_directed_gap (i j : Fin 49) (hij : i.val+1<j.val)
    {p q : UnitSpace} (hp : p∈iChildBlock i) (hq : q∈iChildBlock j) :
    (1/14 : ℝ)≤directedHeightCost q p := by
  rw [iChildBlock_eq_boxes] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact IntegerBox.ordered_directed_cost_gap (source_i_nonadjacent_ordered_boxes i j hij 0 0) hp hq
  · exact IntegerBox.ordered_directed_cost_gap (source_i_nonadjacent_ordered_boxes i j hij 0 1) hp hq
  · exact IntegerBox.ordered_directed_cost_gap (source_i_nonadjacent_ordered_boxes i j hij 1 0) hp hq
  · exact IntegerBox.ordered_directed_cost_gap (source_i_nonadjacent_ordered_boxes i j hij 1 1) hp hq

 theorem iThickCore_lateral_le_five_halves {p : UnitSpace} (hp : p∈iThickCore) :
    |p 0|≤5/2 ∧ |p 1|≤5/2 := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hp
  rw [iChildBlock_eq_boxes] at hj
  obtain ⟨a,ha⟩ : ∃a : Fin 2,p∈scaledIntegerBox 14 (iChildBox j a) := by
    rcases hj with hj | hj
    · exact ⟨0,hj⟩
    · exact ⟨1,hj⟩
  obtain ⟨hx0,hx1,hy0,hy1,hz0,hz1⟩ := source_i_tube_box_margins j a
  have hx0' : (-35 : ℝ)≤((iChildBox j a).lower 0 : ℝ) := by exact_mod_cast hx0
  have hx1' : ((iChildBox j a).upper 0 : ℝ)≤35 := by exact_mod_cast hx1
  have hy0' : (-35 : ℝ)≤((iChildBox j a).lower 1 : ℝ) := by exact_mod_cast hy0
  have hy1' : ((iChildBox j a).upper 1 : ℝ)≤35 := by exact_mod_cast hy1
  have hpx := ha 0
  have hpy := ha 1
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end RicciVerification.Grushin.Wu
end

#print axioms RicciVerification.Grushin.Wu.source_i_nonadjacent_ordered_boxes
#print axioms RicciVerification.Grushin.Wu.source_i_tube_box_margins
#print axioms RicciVerification.Grushin.Wu.IntegerBox.ordered_directed_cost_gap
#print axioms RicciVerification.Grushin.Wu.iChildBlock_ordered_directed_gap
#print axioms RicciVerification.Grushin.Wu.iThickCore_lateral_le_five_halves
