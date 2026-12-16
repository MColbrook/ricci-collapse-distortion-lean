module

public import RicciVerification.L1IntrinsicOrder
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Support

/-! Actual finite smooth graphs for the constructive L1 endpoint.
The record contains ordinary regularity/support properties, not any
endpoint distortion, oscillation, energy or partition conclusion. The
zero graph and finite additions are constructed with proofs. Global
Lipschitz witnesses follow from Mathlib's compact-C1 theorem, with no
new axioms. Later quantitative witnesses may replace these by the proved
flow-independence theorem. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section

structure CompactGraph where
  toFun : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun
  support_unit : Function.support toFun ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  nonnegative : ∀ q, 0 ≤ toFun q

instance : CoeFun CompactGraph (fun _ => ℝ × ℝ → ℝ) := ⟨CompactGraph.toFun⟩

namespace CompactGraph

theorem exists_lipschitz (ψ : CompactGraph) : ∃ K : ℝ≥0, LipschitzWith K ψ :=
  ContDiff.lipschitzWith_of_hasCompactSupport ψ.compact ψ.smooth (by simp)

def lipBound (ψ : CompactGraph) : ℝ≥0 := Classical.choose ψ.exists_lipschitz
lemma lipschitz (ψ : CompactGraph) : LipschitzWith ψ.lipBound ψ := Classical.choose_spec ψ.exists_lipschitz

/-- The actual initial graph in the source iteration. -/
def zero : CompactGraph where
  toFun := fun _ => 0
  smooth := contDiff_const
  compact := by
    change HasCompactSupport (0 : (ℝ × ℝ) → ℝ)
    exact HasCompactSupport.zero
  support_unit := by intro q hq; simp at hq
  nonnegative := fun _ => le_rfl

@[simp] lemma zero_apply (q : ℝ × ℝ) : zero q = 0 := rfl

lemma boundary_zero (ψ : CompactGraph) (x : ℝ) : ψ (x,0) = 0 := by
  by_contra hh
  have h := ψ.support_unit hh
  exact (lt_irrefl (0 : ℝ)) h.2.1

lemma boundary_one (ψ : CompactGraph) (x : ℝ) : ψ (x,1) = 0 := by
  by_contra hh
  have h := ψ.support_unit hh
  exact (lt_irrefl (1 : ℝ)) h.2.2

/-- Actual compactly supported graph addition. -/
def add (ψ φ : CompactGraph) : CompactGraph where
  toFun := fun q => ψ q+φ q
  smooth := ψ.smooth.add φ.smooth
  compact := by
    change HasCompactSupport (ψ.toFun+φ.toFun)
    exact ψ.compact.add φ.compact
  support_unit := by
    intro q hq
    by_contra hh
    have hψ : ψ q = 0 := by
      by_contra hn
      exact hh (ψ.support_unit hn)
    have hφ : φ q = 0 := by
      by_contra hn
      exact hh (φ.support_unit hn)
    apply hq
    change ψ q+φ q = 0
    rw [hψ,hφ]
    simp
  nonnegative := fun q => add_nonneg (ψ.nonnegative q) (φ.nonnegative q)

@[simp] lemma add_apply (ψ φ : CompactGraph) (q : ℝ × ℝ) : add ψ φ q = ψ q+φ q := rfl

lemma height_bound (ψ : CompactGraph) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q, |ψ q| ≤ B := by
  obtain ⟨C,hC⟩ := ψ.smooth.continuous.bounded_above_of_compact_support ψ.compact
  have hb (q : ℝ × ℝ) : |ψ q| ≤ C := by simpa only [Real.norm_eq_abs] using hC q
  exact ⟨|C|,abs_nonneg C,fun q => (hb q).trans (le_abs_self C)⟩

lemma zero_flow (x z s : ℝ) : intrinsicFlow zero zero.lipschitz (x,z) s = (x+s,z) :=
  intrinsicFlow_boundary zero zero.lipschitz z (fun _ => rfl) x s

end CompactGraph

/-- Changing only a proved Lipschitz witness leaves the actual ODE flow
unchanged. This allows quantitative bounds for the same constructed graph. -/
theorem intrinsicFlow_witness_independent (ψ : ℝ × ℝ → ℝ) {K K' : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hψ' : LipschitzWith K' ψ) (q : ℝ × ℝ) :
    intrinsicFlow ψ hψ q = intrinsicFlow ψ hψ' q :=
  ODE.globalSolution_congr (intrinsicField ψ) (intrinsicField_lipschitz hψ)
    (intrinsicField_lipschitz hψ') q

#print axioms CompactGraph.exists_lipschitz
#print axioms CompactGraph.zero
#print axioms CompactGraph.add
#print axioms CompactGraph.zero_flow
#print axioms intrinsicFlow_witness_independent

end
end RicciVerification.L1Endpoint
