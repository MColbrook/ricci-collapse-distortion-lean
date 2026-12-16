module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Generic compactness from constructed eventual finite approximations.
Primary GPT-6 assembly reuses Metric.totallyBounded_iff, closure of total
boundedness, complete closed-set compactness and compact sequential
extraction. Their original pinned Mathlib authorship and Apache2 notices
are retained, including Jeremy Avigad, Robert Y. Lewis, Johannes Holzl,
Mario Carneiro, Sebastien Gouezel, Patrick Massot and Yury Kudryashov.

This is an abstract metric-space supplier. Its finite approximation
hypothesis must be proved for any application; it is not supplied as an
unproved geometric premise. The construction adds the finite early prefix
to each tail net. In a complete metric space the range closure is compact
and a strictly increasing subsequence converges. No properness or
finite-dimensional assumption is used. This module alone makes no
Heisenberg compactness, halfspace or Naor--Young assertion. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter
open scoped Topology
namespace RicciVerification.FinitePrototypeCompactness
universe u
variable {X : Type u} [MetricSpace X]

 def EventuallyFiniteApproximation (f : ℕ→X) : Prop :=
  ∀ε : ℝ,0<ε→∃F : Set X,F.Finite ∧
    ∀ᶠn : ℕ in atTop,∃v∈F,dist (f n) v<ε

 theorem totallyBounded_range_of_eventual_approximation (f : ℕ→X)
    (hf : EventuallyFiniteApproximation f) : TotallyBounded (Set.range f) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨F,hF,happrox⟩ := hf ε hε
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp happrox
  let P : Set X := Set.range (fun i : Fin N => f i.val)
  refine ⟨F∪P,hF.union (Set.finite_range _),?_⟩
  rintro x ⟨n,rfl⟩
  simp only [Set.mem_iUnion]
  by_cases hn : N≤n
  · obtain ⟨v,hv,hd⟩ := hN n hn
    exact ⟨v,Or.inl hv,Metric.mem_ball.mpr hd⟩
  · refine ⟨f n,Or.inr ⟨⟨n,lt_of_not_ge hn⟩,rfl⟩,?_⟩
    simpa only [Metric.mem_ball,dist_self] using hε

 theorem isCompact_closure_range_of_eventual_approximation [CompleteSpace X]
    (f : ℕ→X) (hf : EventuallyFiniteApproximation f) :
    IsCompact (closure (Set.range f)) :=
  (totallyBounded_range_of_eventual_approximation f hf).closure.isCompact_of_isClosed
    isClosed_closure

 theorem exists_convergent_subsequence_of_eventual_approximation [CompleteSpace X]
    (f : ℕ→X) (hf : EventuallyFiniteApproximation f) :
    ∃v∈closure (Set.range f),∃φ : ℕ→ℕ,StrictMono φ ∧ Tendsto (f∘φ) atTop (𝓝 v) :=
  (isCompact_closure_range_of_eventual_approximation f hf).tendsto_subseq
    (fun n => subset_closure ⟨n,rfl⟩)

end RicciVerification.FinitePrototypeCompactness

#print axioms RicciVerification.FinitePrototypeCompactness.EventuallyFiniteApproximation
#print axioms RicciVerification.FinitePrototypeCompactness.totallyBounded_range_of_eventual_approximation
#print axioms RicciVerification.FinitePrototypeCompactness.isCompact_closure_range_of_eventual_approximation
#print axioms RicciVerification.FinitePrototypeCompactness.exists_convergent_subsequence_of_eventual_approximation
