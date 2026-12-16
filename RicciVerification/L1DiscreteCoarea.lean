module

public import TauCeti.Algebra.BigOperators.Finset.LayerCake.Real
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite discrete coarea for signed real functions. This is the finite-cut
reduction used in Naor--Young, Lemma 28 (arXiv:1701.00620, v2). The common
nonnegative layer widths are reused from the pinned Tau Ceti finite real
layer-cake proof (Apache-2.0; Tau Ceti contributors), rather than postulated.
All cuts below are actual finite subsets, even on an infinite domain and
for a signed function. This module proves a reduction only: it supplies no
uniform Heisenberg vertical-perimeter bound. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Finset Function
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section

variable {X : Type*} [DecidableEq X]

def cutIndicator (s : Finset X) (x : X) : ℝ := if x ∈ s then 1 else 0

lemma cutIndicator_abs_sub (s : Finset X) (x y : X) :
    |cutIndicator s x-cutIndicator s y| = if (x ∈ s) = (y ∈ s) then 0 else 1 := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [cutIndicator,hx,hy]

/-- One finite family of genuine finite cuts represents every pair
of a nonnegative finitely supported real function simultaneously. -/
theorem nonnegative_finite_cut_decomposition {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfin : f.HasFiniteSupport) :
    ∃ (w : ℝ →₀ ℝ) (A : ℝ → Finset X), (∀ t, 0 ≤ w t) ∧
      ∀ x y, |f x-f y| = ∑ t ∈ w.support,
        w t * |cutIndicator (A t) x-cutIndicator (A t) y| := by
  classical
  let S := hfin.toFinset
  obtain ⟨w,hw,hws,hwe⟩ :=
    (insert 0 (S.image f)).exists_finsupp_sum_ite_lt_eq (by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · obtain ⟨x,_,rfl⟩ := mem_image.mp ha
        exact hf x)
  have hfS (x : X) (hx : x ∉ S) : f x = 0 :=
    not_not.mp fun h => hx (hfin.mem_toFinset.mpr h)
  have hrep (x : X) : w.sum (fun t c => if t < f x then c else 0) = f x := by
    apply hwe
    by_cases hx : x ∈ S
    · exact mem_insert_of_mem (mem_image_of_mem f hx)
    · simp [hfS x hx]
  let A (t : ℝ) := S.filter (fun x => t < f x)
  have hlevel (t : ℝ) (ht : 0 ≤ t) (x : X) : x ∈ A t ↔ t < f x := by
    simp only [A,mem_filter]
    exact ⟨And.right,fun h => ⟨hfin.mem_toFinset.mpr (ne_of_gt (ht.trans_lt h)),h⟩⟩
  refine ⟨w,A,hw,?_⟩
  intro x y
  calc
    |f x-f y| = w.sum (fun t c => c *
        |(if t < f x then (1 : ℝ) else 0)-(if t < f y then (1 : ℝ) else 0)|) := by
      rw [←w.abs_sum_ite_lt_sub hw,hrep,hrep]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      simp only [cutIndicator,hlevel t (hws t ht).1]

lemma abs_sub_positive_negative_parts (a b : ℝ) :
    |a-b| = |max a 0-max b 0| + |max (-a) 0-max (-b) 0| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp only [max_eq_left ha,max_eq_left hb,max_eq_right (neg_nonpos.mpr ha),
      max_eq_right (neg_nonpos.mpr hb),sub_self,abs_zero,add_zero]
  · have hb' : b ≤ 0 := (lt_of_not_ge hb).le
    simp only [max_eq_left ha,max_eq_right hb',max_eq_right (neg_nonpos.mpr ha),
      max_eq_left (neg_nonneg.mpr hb'),sub_zero,zero_sub,abs_neg,
      abs_of_nonneg ha,abs_of_nonneg (neg_nonneg.mpr hb'),abs_of_nonneg (sub_nonneg.mpr (hb'.trans ha))]
    ring
  · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
    simp only [max_eq_right ha',max_eq_left hb,max_eq_left (neg_nonneg.mpr ha'),
      max_eq_right (neg_nonpos.mpr hb),sub_zero,zero_sub,abs_neg,
      abs_of_nonneg hb,abs_of_nonneg (neg_nonneg.mpr ha'),abs_of_nonpos (sub_nonpos.mpr (ha'.trans hb))]
    ring
  · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
    have hb' : b ≤ 0 := (lt_of_not_ge hb).le
    simp only [max_eq_right ha',max_eq_right hb',max_eq_left (neg_nonneg.mpr ha'),
      max_eq_left (neg_nonneg.mpr hb'),sub_self,abs_zero,zero_add]
    rw [neg_sub_neg,abs_sub_comm]

/-- Exact signed finite coarea: one finite family of finite cuts and
nonnegative weights represents every pair distance simultaneously. Empty
support and negative values are included, without cofinite level sets. -/
theorem signed_finite_cut_decomposition {f : X → ℝ} (hfin : f.HasFiniteSupport) :
    ∃ (I : Finset (ℝ ⊕ ℝ)) (w : ℝ ⊕ ℝ → ℝ) (A : ℝ ⊕ ℝ → Finset X),
      (∀ i ∈ I, 0 ≤ w i) ∧
      ∀ x y, |f x-f y| = ∑ i ∈ I, w i * |cutIndicator (A i) x-cutIndicator (A i) y| := by
  classical
  let p (x : X) := max (f x) 0
  let n (x : X) := max (-f x) 0
  have hpfin : p.HasFiniteSupport := hfin.fun_comp (g := fun a : ℝ => max a 0) (by simp)
  have hnfin : n.HasFiniteSupport := hfin.fun_comp (g := fun a : ℝ => max (-a) 0) (by simp)
  obtain ⟨wp,Ap,hwp,hp⟩ := nonnegative_finite_cut_decomposition (f := p)
    (fun x => le_max_right _ _) hpfin
  obtain ⟨wn,An,hwn,hn⟩ := nonnegative_finite_cut_decomposition (f := n)
    (fun x => le_max_right _ _) hnfin
  refine ⟨wp.support.disjSum wn.support,Sum.elim wp wn,Sum.elim Ap An,?_,?_⟩
  · intro i hi
    cases i with
    | inl t => exact hwp t
    | inr t => exact hwn t
  · intro x y
    rw [Finset.sum_disjSum]
    simpa only [Sum.elim_inl,Sum.elim_inr,←hp x y,←hn x y,p,n] using
      abs_sub_positive_negative_parts (f x) (f y)

/-- Coarea commutes with any finite collection of oriented edges. No
translation or commutativity assumption occurs: this applies verbatim to
the actual right horizontal and central Heisenberg edges. -/
theorem signed_finite_edge_coarea {f : X → ℝ} (hfin : f.HasFiniteSupport) :
    ∃ (I : Finset (ℝ ⊕ ℝ)) (w : ℝ ⊕ ℝ → ℝ) (A : ℝ ⊕ ℝ → Finset X),
      (∀ i ∈ I, 0 ≤ w i) ∧
      ∀ {E : Type*} (S : Finset E) (u v : E → X),
        (∑ e ∈ S, |f (v e)-f (u e)|) =
          ∑ i ∈ I, w i * ∑ e ∈ S, |cutIndicator (A i) (v e)-cutIndicator (A i) (u e)| := by
  obtain ⟨I,w,A,hw,hrep⟩ := signed_finite_cut_decomposition hfin
  refine ⟨I,w,A,hw,?_⟩
  intro E S u v
  simp_rw [hrep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

#print axioms nonnegative_finite_cut_decomposition
#print axioms signed_finite_cut_decomposition
#print axioms signed_finite_edge_coarea

end
end RicciVerification.L1Perimeter
