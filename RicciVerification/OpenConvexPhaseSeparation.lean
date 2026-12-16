module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

/-! Exact halfspace separation of two open convex phases with dense union.

This is an authorized, exclusive, unexecuted draft authored by the Codex AI
agent source_inventory. That author participated in earlier upstream planning
and source reviews and is excluded from independent complete-body reviews of
this authored module. No Lean, SSH, native checks, logs or Comparator were run
by the author. A later native check and independent reviews are separate.

The main theorem retains explicit openness, convexity, nonemptiness,
disjointness and density hypotheses. It constructs a nonzero continuous real
linear functional f and a threshold c with the fixed orientation
U = {x | f x < c} and V = {x | c < f x}.

The ambient hypotheses are those of a real topological vector space with
continuous addition and scalar multiplication. In particular the result
applies to every real normed space, without completeness or finite dimension.
No separation functional or halfspace equality is supplied as a premise.

The actual geometric Hahn--Banach theorem first gives strict inequalities on
both open phases. Density then puts each open halfspace in the closure of its
phase: every nonempty open subset of that halfspace meets the dense union and
cannot meet the opposite phase. The pinned convex interior-of-closure theorem
upgrades this to membership in the original open convex phase.

The geometric separation proof is reused from
Mathlib.Analysis.LocallyConvex.Separation, whose original Apache 2.0 copyright
and authorship are Bhavik Mehta and Yael Dillies. Convex closure/interior proofs
are reused from Mathlib.Analysis.Convex.Topology, retaining Alexander Bentkamp's
and Yury Kudryashov's original Apache 2.0 attribution. The neighborhood, density
and continuity interfaces retain the original pinned Mathlib contributors'
attribution through these imports.

This theorem does not prove convexity of Heisenberg essential phases, any
relative-phase or line-propagation premise, a hyperplane measure statement,
monotone-set classification or the Naor--Young endpoint. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace RicciVerification.OpenConvexPhaseSeparation
noncomputable section

/-- An open region avoiding the second part of a dense union lies in the
closure of its first part. No vector-space hypotheses are needed here. -/
theorem open_subset_closure_of_dense_union
    {X : Type*} [TopologicalSpace X] {U V W : Set X}
    (hdense : Dense (U ∪ V)) (hW : IsOpen W) (hWV : Disjoint W V) :
    W ⊆ closure U := by
  intro x hx
  rw [mem_closure_iff]
  intro O hO hxO
  obtain ⟨y,hyOW,hyUV⟩ :=
    hdense.inter_open_nonempty (O ∩ W) (hO.inter hW) ⟨x,hxO,hx⟩
  rcases hyUV with hyU | hyV
  · exact ⟨y,hyOW.1,hyU⟩
  · exact (Set.disjoint_left.mp hWV hyOW.2 hyV).elim

/-- An open subset of the closure of a nonempty open convex set already lies
in that convex set. This uses actual convex regularity, not an assumed closure
equality. -/
theorem open_subset_open_convex_of_subset_closure
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {U W : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUn : U.Nonempty) (hWo : IsOpen W) (hWU : W ⊆ closure U) :
    W ⊆ U := by
  have hUi : (interior U).Nonempty := by
    simpa only [hUo.interior_eq] using hUn
  have hregular : interior (closure U) = U :=
    (hUc.interior_closure_eq_interior_of_nonempty_interior hUi).trans hUo.interior_eq
  have hinside : W ⊆ interior (closure U) := interior_maximal hWU hWo
  rwa [hregular] at hinside

/-- Disjoint nonempty open convex phases with dense union are exactly the two
strict halfspaces of one nonzero continuous linear functional. The orientation
is U below c and V above c. No finite-dimensional or completeness hypothesis
is required. -/
theorem exists_nonzero_dual_exact_halfspaces
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (U V : Set E) (hUo : IsOpen U) (hVo : IsOpen V)
    (hUc : Convex ℝ U) (hVc : Convex ℝ V)
    (hUn : U.Nonempty) (hVn : V.Nonempty)
    (hdisj : Disjoint U V) (hdense : Dense (U ∪ V)) :
    ∃ (f : E →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧
      U = {x : E | f x < c} ∧ V = {x : E | c < f x} := by
  obtain ⟨f,c,hfU,hfV⟩ :=
    geometric_hahn_banach_open_open hUc hUo hVc hVo hdisj
  have hf : f ≠ 0 := by
    intro hf0
    obtain ⟨u,hu⟩ := hUn
    obtain ⟨v,hv⟩ := hVn
    have hstrict : f u < f v := (hfU u hu).trans (hfV v hv)
    have hzero : (0 : ℝ) < 0 := by
      simpa only [hf0,zero_apply] using hstrict
    exact (lt_irrefl (0 : ℝ)) hzero
  have hLo : IsOpen {x : E | f x < c} :=
    isOpen_lt f.continuous continuous_const
  have hRo : IsOpen {x : E | c < f x} :=
    isOpen_lt continuous_const f.continuous
  have hLV : Disjoint {x : E | f x < c} V := by
    apply Set.disjoint_left.mpr
    intro x hx hxV
    exact (not_lt_of_ge (hfV x hxV).le) hx
  have hRU : Disjoint {x : E | c < f x} U := by
    apply Set.disjoint_left.mpr
    intro x hx hxU
    exact (not_lt_of_ge (hfU x hxU).le) hx
  have hLclosure : {x : E | f x < c} ⊆ closure U :=
    open_subset_closure_of_dense_union hdense hLo hLV
  have hdenseVU : Dense (V ∪ U) := by
    simpa only [Set.union_comm] using hdense
  have hRclosure : {x : E | c < f x} ⊆ closure V :=
    open_subset_closure_of_dense_union hdenseVU hRo hRU
  have hLU : {x : E | f x < c} ⊆ U :=
    open_subset_open_convex_of_subset_closure hUo hUc hUn hLo hLclosure
  have hRV : {x : E | c < f x} ⊆ V :=
    open_subset_open_convex_of_subset_closure hVo hVc hVn hRo hRclosure
  refine ⟨f,c,hf,?_,?_⟩
  · ext x
    exact ⟨fun hx => hfU x hx,fun hx => hLU hx⟩
  · ext x
    exact ⟨fun hx => hfV x hx,fun hx => hRV hx⟩

end
end RicciVerification.OpenConvexPhaseSeparation

#print axioms RicciVerification.OpenConvexPhaseSeparation.open_subset_closure_of_dense_union
#print axioms RicciVerification.OpenConvexPhaseSeparation.open_subset_open_convex_of_subset_closure
#print axioms RicciVerification.OpenConvexPhaseSeparation.exists_nonzero_dual_exact_halfspaces
