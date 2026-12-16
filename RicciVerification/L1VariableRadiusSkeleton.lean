module

public import RicciVerification.L1ResolvedBoundaryConeFree
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Constructed finite variable-resolution skeletons in the actual source.

Author: primary Codex AI. This uses the separately credited actual polygon
gauge and integer-box/word-ball suppliers. Canonical finite strong induction,
finite maximum selection, absolute values, casts, group inversion and
proof-producing algebra retain their pinned Lean/Mathlib Apache 2.0 notices.
The finite maximum interface is Finset.exists_max_image, not an assumed
covering or packing theorem.

Finite strong induction selects a point of maximum assigned natural radius,
removes its actual close neighbors, and repeats on a STRICT subset. The
resulting points are pairwise resolved, and every original point is close
to a selected point with radius at least its own. The source specialization
uses the actual symmetric polygon gauge. Its selected pair separation is
strictly greater than 64*(r_p+r_q+2); actual coverage is in a word ball of
radius 3584*(r_q+1). Gauge symmetry and conversion to genuine integer boxes
and word balls are proved, with the signed central shear retained.

All finite sets, including the empty set, and zero assigned radii are
allowed. This constructs resolved skeletons, not coherent affine models or
a corona decomposition. A subsequent application of the resolved-pair slope
lemma must still prove its model, regularity, coefficient and tilt guards.
No graph, cut-profile or NY conclusion is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1VariableRadiusSkeleton
noncomputable section
open Lattice L1Perimeter L1ResolvedBoundaryConeFree
attribute [local instance] Classical.propDecidable

/-- A finite maximum-radius greedy selection, proved for any symmetric relation. -/
theorem finite_weighted_selection {α : Type*} (B : Finset α) (radius : α → ℕ)
    (close : α → α → Prop) (hrefl : ∀p,close p p)
    (hsymm : ∀p q,close p q → close q p) :
    ∃S : Finset α,S⊆B ∧ (B.Nonempty → S.Nonempty) ∧
      (∀p∈S,∀q∈S,p≠q → ¬close p q) ∧
      ∀p∈B,∃q∈S,radius p≤radius q ∧ close p q := by
  classical
  refine Finset.strongInductionOn B ?_
  intro F ih
  by_cases hF : F.Nonempty
  · obtain ⟨a,ha,hmax⟩ := F.exists_max_image radius hF
    let D : Finset α := F.filter (fun p => ¬close a p)
    have hsub : D⊆F := Finset.filter_subset _ _
    have hstrict : D⊂F := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub,?_⟩
      intro he
      have hamem : a∈D := by rw [he];exact ha
      exact (Finset.mem_filter.mp hamem).2 (hrefl a)
    obtain ⟨S,hSD,_hSne,hsep,hcover⟩ := ih D hstrict
    have hSF : S⊆F := hSD.trans hsub
    refine ⟨insert a S,Finset.insert_subset_iff.mpr ⟨ha,hSF⟩,?_,?_,?_⟩
    · intro _
      exact ⟨a,Finset.mem_insert_self a S⟩
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with hpa | hpS
      · subst p
        rcases Finset.mem_insert.mp hq with hqa | hqS
        · subst q
          exact False.elim (hpq rfl)
        · exact (Finset.mem_filter.mp (hSD hqS)).2
      · rcases Finset.mem_insert.mp hq with hqa | hqS
        · subst q
          intro hpa
          exact (Finset.mem_filter.mp (hSD hpS)).2 (hsymm p a hpa)
        · exact hsep p hpS q hqS hpq
    · intro p hp
      by_cases hpa : close p a
      · exact ⟨a,Finset.mem_insert_self a S,hmax p hp,hpa⟩
      · have hpD : p∈D := Finset.mem_filter.mpr ⟨hp,fun h => hpa (hsymm a p h)⟩
        obtain ⟨q,hq,hr,hclose⟩ := hcover p hpD
        exact ⟨q,Finset.mem_insert_of_mem hq,hr,hclose⟩
  · refine ⟨∅,Finset.empty_subset F,?_,?_,?_⟩
    · intro h
      exact False.elim (hF h)
    · intro p hp
      exact False.elim (Finset.notMem_empty p hp)
    · intro p hp
      exact False.elim (hF ⟨p,hp⟩)

theorem horizontalL1_inverse (g : HeisenbergPoint 2) :
    horizontalL1 (heisenbergInv g)=horizontalL1 g := by
  simp [horizontalL1,heisenbergInv]

theorem symmetricZ_inverse (g : HeisenbergPoint 2) :
    symmetricZ (heisenbergInv g)= -symmetricZ g := by
  simp only [symmetricZ,heisenbergInv,Fin.sum_univ_two]
  ring

theorem polygonGauge_inverse (g : HeisenbergPoint 2) :
    polygonGauge (heisenbergInv g)=polygonGauge g := by
  simp only [polygonGauge,horizontalL1_inverse,symmetricZ_inverse,abs_neg]

theorem boundaryPairGauge_symm (p q : Point 2) :
    boundaryPairGauge p q=boundaryPairGauge q p := by
  have he : p⁻¹*q=(q⁻¹*p)⁻¹ := by simp
  unfold boundaryPairGauge
  rw [he,realify_inv,polygonGauge_inverse]

theorem boundaryPairGauge_self (p : Point 2) : boundaryPairGauge p p=0 := by
  simp [boundaryPairGauge,polygonGauge,horizontalL1,symmetricZ,realify]

/-- Gauge control implies membership in an ACTUAL source integer box. -/
theorem gauge_relative_mem_integerBox (p q : Point 2) (n : ℕ)
    (hbound : boundaryPairGauge p q≤(n : ℝ)) : p⁻¹*q∈integerBox 2 (2*n) := by
  let h := p⁻¹*q
  let g := realify h
  have hG : polygonGauge g≤(n : ℝ) := hbound
  have h0 : 0≤polygonGauge g := polygonGauge_nonneg g
  have hH : horizontalL1 g≤(n : ℝ) := (horizontalL1_le_polygonGauge g).trans hG
  have hx (j : Fin 2) : |g.x j|≤(n : ℝ) := (horizontal_coordinates_le g j).1.trans hH
  have hy (j : Fin 2) : |g.y j|≤(n : ℝ) := (horizontal_coordinates_le g j).2.trans hH
  have hpow : (polygonGauge g)^2≤(n : ℝ)^2 := pow_le_pow_left₀ h0 hG 2
  have hsym : |symmetricZ g|≤(n : ℝ)^2/2 :=
    (symmetricZ_le_polygonGauge g).trans (div_le_div_of_nonneg_right hpow (by norm_num))
  have hp (j : Fin 2) : |g.x j*g.y j|≤(n : ℝ)^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hx j) (hy j) (abs_nonneg _) (Nat.cast_nonneg n)
  have hsum : |g.x 0*g.y 0+g.x 1*g.y 1|≤2*(n : ℝ)^2 := by
    have hb := (abs_add_le _ _).trans (add_le_add (hp 0) (hp 1))
    nlinarith only [hb]
  have hhalf : |(g.x 0*g.y 0+g.x 1*g.y 1)/2|≤(n : ℝ)^2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    linarith only [hsum]
  have hid : g.z=symmetricZ g+(g.x 0*g.y 0+g.x 1*g.y 1)/2 := by
    unfold symmetricZ
    ring
  have hz : |g.z|≤4*(n : ℝ)^2 := by
    rw [hid]
    have hb := (abs_add_le _ _).trans (add_le_add hsym hhalf)
    nlinarith only [hb,sq_nonneg (n : ℝ)]
  apply (mem_integerBox _).mpr
  have hx' (j : Fin 2) : |(h.x j : ℝ)|≤((2*n : ℕ) : ℝ) := by
    change |g.x j|≤_
    push_cast
    nlinarith [hx j,Nat.cast_nonneg (α:=ℝ) n]
  have hy' (j : Fin 2) : |(h.y j : ℝ)|≤((2*n : ℕ) : ℝ) := by
    change |g.y j|≤_
    push_cast
    nlinarith [hy j,Nat.cast_nonneg (α:=ℝ) n]
  have hz' : |(h.z : ℝ)|≤(((2*n : ℕ) : ℝ))^2 := by
    change |g.z|≤_
    push_cast
    nlinarith only [hz]
  exact ⟨fun j => by exact_mod_cast hx' j,fun j => by exact_mod_cast hy' j,by exact_mod_cast hz'⟩

theorem gauge_mem_leftWordBall (p q : Point 2) {n : ℕ} (hn : 1≤n)
    (hbound : boundaryPairGauge p q≤(n : ℝ)) : q∈leftWordBall p (28*n) := by
  apply (mem_leftWordBall p q).mpr
  simpa only [show 14*(2*n)=28*n by omega] using
    integerBox_mem_wordBall (show 1≤2*n by omega) (gauge_relative_mem_integerBox p q n hbound)

/-- Every finite assigned-radius source set has a resolved, genuinely covering skeleton. -/
theorem exists_resolved_skeleton (B : Finset (Point 2)) (radius : Point 2 → ℕ) :
    ∃S : Finset (Point 2),S⊆B ∧ (B.Nonempty ↔ S.Nonempty) ∧
      (∀p∈S,∀q∈S,p≠q →
        ((64*(radius p+radius q+2) : ℕ) : ℝ)<boundaryPairGauge p q) ∧
      ∀p∈B,∃q∈S,radius p≤radius q ∧ p∈leftWordBall q (3584*(radius q+1)) := by
  let close : Point 2 → Point 2 → Prop :=
    fun p q => boundaryPairGauge p q≤((64*(radius p+radius q+2) : ℕ) : ℝ)
  have hrefl (p : Point 2) : close p p := by
    dsimp only [close]
    rw [boundaryPairGauge_self]
    positivity
  have hsymm (p q : Point 2) (hpq : close p q) : close q p := by
    dsimp only [close] at hpq ⊢
    simpa only [boundaryPairGauge_symm q p,Nat.add_comm (radius q) (radius p)] using hpq
  obtain ⟨S,hS,hne,hsep,hcover⟩ := finite_weighted_selection B radius close hrefl hsymm
  refine ⟨S,hS,⟨hne,fun h => h.mono hS⟩,?_,?_⟩
  · intro p hp q hq hpq
    exact lt_of_not_ge (hsep p hp q hq hpq)
  · intro p hp
    obtain ⟨q,hq,hr,hclose⟩ := hcover p hp
    refine ⟨q,hq,hr,?_⟩
    have hn : 1≤128*(radius q+1) := by omega
    have hNat : 64*(radius p+radius q+2)≤128*(radius q+1) := by omega
    have hreal : ((64*(radius p+radius q+2) : ℕ) : ℝ)≤
        ((128*(radius q+1) : ℕ) : ℝ) := by exact_mod_cast hNat
    have hbound : boundaryPairGauge q p≤((128*(radius q+1) : ℕ) : ℝ) := by
      rw [boundaryPairGauge_symm q p]
      exact hclose.trans hreal
    simpa only [show 28*(128*(radius q+1))=3584*(radius q+1) by omega] using
      gauge_mem_leftWordBall q p hn hbound

end
end RicciVerification.L1VariableRadiusSkeleton

#print axioms RicciVerification.L1VariableRadiusSkeleton.finite_weighted_selection
#print axioms RicciVerification.L1VariableRadiusSkeleton.horizontalL1_inverse
#print axioms RicciVerification.L1VariableRadiusSkeleton.symmetricZ_inverse
#print axioms RicciVerification.L1VariableRadiusSkeleton.polygonGauge_inverse
#print axioms RicciVerification.L1VariableRadiusSkeleton.boundaryPairGauge_symm
#print axioms RicciVerification.L1VariableRadiusSkeleton.boundaryPairGauge_self
#print axioms RicciVerification.L1VariableRadiusSkeleton.gauge_relative_mem_integerBox
#print axioms RicciVerification.L1VariableRadiusSkeleton.gauge_mem_leftWordBall
#print axioms RicciVerification.L1VariableRadiusSkeleton.exists_resolved_skeleton
