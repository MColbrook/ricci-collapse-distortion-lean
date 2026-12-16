module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Exhaustive subsequence regimes for two actual nonnegative scalar
sequences. Compactness of the canonical extended nonnegative reals is
used only to extract limits; the resulting finite and infinite limits
are stated for the original real sequences. Reuses Mathlib contributors'
canonical sequential compactness, ENNReal topology and toReal/ofReal
proofs (Apache-2.0). No geometric convergence conclusion is assumed. -/
@[expose] public section
open Filter
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Blowdown
noncomputable section

 theorem nonnegative_subsequence_limit_or_escape (x : ℕ → ℝ) (hx : ∀n,0≤x n) :
    ∃φ : ℕ → ℕ,StrictMono φ ∧
      ((∃a : ℝ,0≤a ∧ Tendsto (x ∘ φ) atTop (𝓝 a)) ∨ Tendsto (x ∘ φ) atTop atTop) := by
  obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq (fun n => ENNReal.ofReal (x n))
  refine ⟨φ,hφ,?_⟩
  by_cases hat : a=⊤
  · right
    apply ENNReal.tendsto_ofReal_nhds_top.mp
    simpa only [hat,Function.comp_def] using ha
  · left
    refine ⟨a.toReal,ENNReal.toReal_nonneg,?_⟩
    have ht := (ENNReal.tendsto_toReal hat).comp ha
    have he (n : ℕ) : (ENNReal.ofReal (x (φ n))).toReal=x (φ n) :=
      ENNReal.toReal_ofReal (hx (φ n))
    simpa only [Function.comp_def,he] using ht

 theorem two_nonnegative_subsequence_regimes (x y : ℕ → ℝ)
    (hx : ∀n,0≤x n) (hy : ∀n,0≤y n) :
    ∃φ : ℕ → ℕ,StrictMono φ ∧
      ((∃u : ℝ,0≤u ∧ Tendsto (x ∘ φ) atTop (𝓝 u)) ∨
      (Tendsto (x ∘ φ) atTop atTop ∧ Tendsto (y ∘ φ) atTop (𝓝 0)) ∨
      (∃σ : ℝ,0<σ ∧ Tendsto (x ∘ φ) atTop atTop ∧ Tendsto (y ∘ φ) atTop (𝓝 σ)) ∨
      (Tendsto (x ∘ φ) atTop atTop ∧ Tendsto (y ∘ φ) atTop atTop)) := by
  obtain ⟨φ,hφ,hcases⟩ := nonnegative_subsequence_limit_or_escape x hx
  rcases hcases with hfinite|hescape
  · exact ⟨φ,hφ,Or.inl hfinite⟩
  · obtain ⟨ψ,hψ,hcases⟩ := nonnegative_subsequence_limit_or_escape (y ∘ φ) (fun n => hy (φ n))
    have hxp : Tendsto (x ∘ (φ ∘ ψ)) atTop atTop := hescape.comp hψ.tendsto_atTop
    refine ⟨φ ∘ ψ,hφ.comp hψ,Or.inr ?_⟩
    rcases hcases with ⟨σ,hσ,hyp⟩|hyp
    · change Tendsto (y ∘ (φ ∘ ψ)) atTop (𝓝 σ) at hyp
      by_cases hz : σ=0
      · exact Or.inl ⟨hxp,hz ▸ hyp⟩
      · exact Or.inr (Or.inl ⟨σ,lt_of_le_of_ne hσ (Ne.symm hz),hxp,hyp⟩)
    · exact Or.inr (Or.inr ⟨hxp,hyp⟩)

#print axioms nonnegative_subsequence_limit_or_escape
#print axioms two_nonnegative_subsequence_regimes
end
end RicciVerification.Blowdown