module

public import RicciVerification.ObstructionSubmissionData
public import RicciVerification.BanachSubmissionStatement
public import RicciVerification.L1FiniteDistortion
public import RicciVerification.SnowflakeStatement
public import RicciVerification.L1NonembeddingSnowflake

/-! Full source Proposition 4.1 and Corollary 7.2, by actual paid suppliers.

Author: source_inventory Codex AI. The author is excluded from independent
review of these new bodies and discloses prior NY/CK/corona/source geometry
and finite/L1/snowflake proof and shared strategy contributions.

The original Banach sphere-power proof and Hilbert snowflake proof retain
their original authorship. The actual arbitrary-measure L1 endpoint is
lean_reuse_review's scalar/coarea/Bochner/localization assembly, fed by
mathematical_review's finite-cut endpoint and Primary's actual model/corona
geometry; the finite L1/no-QI/snowflake consumers were authored separately
by source_inventory. No imported proof is copied or modified here.

Both canonical conjunctions are proved with their full quantifiers.
No NY, localization, finite lower bound, target embedding, metric comparison,
source extension or desired conclusion is supplied as an extra premise.
The same actual source metric and common positive pair scale are retained.
D>=1 directly supplies D>=0 for the existing snowflake lower suppliers.
The existing constructive Assouad upper/existence theorem is unchanged and
separate from the displayed lower conclusion of source Corollary 7.2.

Canonical real order, norm, Lp and metric interfaces retain their pinned
Lean/Mathlib/Tau Ceti Apache 2.0 authorship. No accepted source, global
instance or custom axiom is introduced or changed. The focused new-leaf
check, if performed, is not a full dependency or Comparator certificate.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false
open MeasureTheory
open scoped ContDiff Manifold ENNReal
universe u v w

namespace RicciVerification.ObstructionSubmission
noncomputable section
open MainSubmission

/-- Full Proposition 4.1 on the literal finite source configurations and
every compatible exact source metric, including arbitrary-measure L1. -/
theorem source_proposition_4_1 : FullLowerDistortionResult.{u,v} := by
  constructor
  · intro q kappa hq hq4 hkappa
    refine ⟨BanachVertical.banachObstructionConstant q kappa,
      BanachVertical.banachObstructionConstant_pos (q:=q) hkappa,?_⟩
    intro p m n hp hm hn g d hg E _inst1 _inst2 _inst3 hmod f D a _hD ha hmap
    exact BanachSubmission.source_finite_banach_lower hq hq4 hkappa hmod hp hm hn
      g d hg f ha hmap
  · refine ⟨L1FiniteDistortion.obstructionConstant,
      L1FiniteDistortion.obstructionConstant_pos,?_⟩
    intro p n hp hn g d hg Ω _inst mu f D a _hD ha hmap
    exact L1FiniteDistortion.source_finite_l1_lower mu hp hn g d hg f ha hmap

/-- Full Corollary 7.2: one pair of positive absolute constants precedes all
source parameters, exponents and arbitrary-dimensional target choices. -/
theorem source_corollary_7_2 : FullSnowflakeResult.{u,v,w} := by
  refine ⟨HilbertVertical.hilbertSnowflakeConstant,L1NonembeddingSnowflake.snowflakeConstant,
    HilbertVertical.hilbertSnowflakeConstant_pos,L1NonembeddingSnowflake.snowflakeConstant_pos,?_,?_⟩
  · intro p m hp hm g d hg alpha halpha halpha1 K H _inst1 _inst2 _inst3 f D a hD ha hmap
    have hD0 : 0≤D := (zero_le_one : (0 : ℝ)≤1).trans hD
    exact Cartesian.source_hilbert_snowflake_lower (𝕜:=K) hp hm g d hg halpha halpha1 ha hD0 f hmap
  · intro p hp g d hg alpha halpha halpha1 Ω _inst mu f D a hD ha hmap
    have hD0 : 0≤D := (zero_le_one : (0 : ℝ)≤1).trans hD
    exact L1NonembeddingSnowflake.source_l1_snowflake_lower mu hp g d hg
      halpha halpha1 ha hD0 f hmap

end
end RicciVerification.ObstructionSubmission

#print axioms RicciVerification.ObstructionSubmission.source_proposition_4_1
#print axioms RicciVerification.ObstructionSubmission.source_corollary_7_2
