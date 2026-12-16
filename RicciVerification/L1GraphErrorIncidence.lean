module

public import RicciVerification.L1LocalTranslatedGraphProfile
public import RicciVerification.L1GraphPhaseLocalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Actual cut/graph comparison through finite error-ball incidences.
Author: primary Codex AI. Actual finite cut indicators, strict real-height
rounding, source central translations and finite nonzero-cover counting are
reused with their separately credited provenance. Canonical finite cardinality,
images, Boolean cases and kernel order/ring proofs retain pinned Lean/Mathlib
Apache2 notices. No native trust is used.
Pointwise Boolean algebra compares the original cut edge with the actual
rounded graph edge plus its two disagreement endpoints, for BOTH graph
orientations. If actual disagreement endpoints are covered by finite balls,
the local error is paid by their ACTUAL incidences. Each incidence is at most
twice the ball volume by injective right multiplication. No profile or error
support conclusion is assumed beyond the displayed actual support cover;
subsequent stopping-distance cutoff and boundary packing pay those incidences.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1GraphErrorIncidence
noncomputable section
open Lattice L1Perimeter L1GraphPhaseLocalization L1LocalTranslatedGraphProfile
open L1HierarchyProfileCover
attribute [local instance] Classical.propDecidable

def errorIndicator (A : Finset (Point 2)) (f : Point 1 → ℤ → ℝ)
    (upper : Bool) (p : Point 2) : ℝ := if p∈A ↔ orientedGraphPhase upper f p then 0 else 1

theorem errorIndicator_nonneg (A : Finset (Point 2)) (f : Point 1 → ℤ → ℝ)
    (upper : Bool) (p : Point 2) : 0≤errorIndicator A f upper p := by
  unfold errorIndicator
  split_ifs <;> norm_num

theorem cut_graph_point_comparison (A : Finset (Point 2)) (f : Point 1 → ℤ → ℝ)
    (upper : Bool) (x y : Point 2) :
    |cutIndicator A y-cutIndicator A x|≤
      |epigraphIndicator (roundedGraph f) y-epigraphIndicator (roundedGraph f) x|+
        errorIndicator A f upper x+errorIndicator A f upper y := by
  have hround (p : Point 2) : p∈intrinsicEpigraph (roundedGraph f) ↔ p∈realHeightEpigraph f := by
    rw [realHeightEpigraph_eq_rounded]
  cases upper <;>
    by_cases hxA : x∈A <;> by_cases hyA : y∈A <;>
      by_cases hxG : x∈realHeightEpigraph f <;> by_cases hyG : y∈realHeightEpigraph f <;>
        norm_num [cutIndicator,epigraphIndicator,errorIndicator,orientedGraphPhase,hround,hxA,hyA,hxG,hyG]

def errorIncidence (T U : Finset (Point 2)) (g : Point 2) : ℝ :=
  (∑x∈T,if x∈U then (1 : ℝ) else 0)+(∑x∈T,if x*g∈U then (1 : ℝ) else 0)

theorem errorIncidence_nonneg (T U : Finset (Point 2)) (g : Point 2) :
    0≤errorIncidence T U g := by unfold errorIncidence;positivity

theorem errorIncidence_volume (T U : Finset (Point 2)) (g : Point 2) :
    errorIncidence T U g≤2*(U.card : ℝ) := by
  have hfirst : (∑x∈T,if x∈U then (1 : ℝ) else 0)≤(U.card : ℝ) := by
    rw [←Finset.sum_filter]
    have hsub : T.filter (fun x => x∈U)⊆U := fun x hx => (Finset.mem_filter.mp hx).2
    have hc : ((T.filter (fun x => x∈U)).card : ℝ)≤(U.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hc
  have hsecond : (∑x∈T,if x*g∈U then (1 : ℝ) else 0)≤(U.card : ℝ) := by
    rw [←Finset.sum_filter]
    let D := T.filter (fun x => x*g∈U)
    have hsub : D.image (fun x => x*g)⊆U := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    have hi : Function.Injective (fun x : Point 2 => x*g) := fun x y h => mul_right_cancel h
    have hc : D.card≤U.card := by
      rw [←Finset.card_image_of_injective D hi]
      exact Finset.card_le_card hsub
    have hc' : (D.card : ℝ)≤(U.card : ℝ) := by exact_mod_cast hc
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using hc'
  unfold errorIncidence
  linarith only [hfirst,hsecond]

theorem errorIncidence_zero (T U : Finset (Point 2)) (g : Point 2)
    (hzero : ∀x∈T,x∉U ∧ x*g∉U) : errorIncidence T U g=0 := by
  unfold errorIncidence
  have h0 : (∑x∈T,if x∈U then (1 : ℝ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [if_neg (hzero x hx).1]
  have h1 : (∑x∈T,if x*g∈U then (1 : ℝ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [if_neg (hzero x hx).2]
  rw [h0,h1,add_zero]

/-- Every charged endpoint is an ACTUAL original cut/graph disagreement point. -/
theorem local_cut_graph_error_cover (A T : Finset (Point 2)) (f : Point 1 → ℤ → ℝ)
    (upper : Bool) (k : ℤ) (S : Finset (Point 2)) (U : Point 2 → Finset (Point 2))
    (hstart : ∀x∈T,¬(x∈A ↔ orientedGraphPhase upper f x) →∃q∈S,x∈U q)
    (hend : ∀x∈T,¬(x*central 2 k∈A ↔ orientedGraphPhase upper f (x*central 2 k)) →
      ∃q∈S,x*central 2 k∈U q) :
    rightLocalCutPerimeter A T (central 2 k)≤
      localGraphPerimeter (roundedGraph f) T k+∑q∈S,errorIncidence T (U q) (central 2 k) := by
  have hpoint (x : Point 2) (hx : x∈T) :
      errorIndicator A f upper x≤∑q∈S,if x∈U q then (1 : ℝ) else 0 := by
    by_cases hgood : x∈A ↔ orientedGraphPhase upper f x
    · simp only [errorIndicator,if_pos hgood]
      positivity
    · obtain ⟨q,hq,hxq⟩ := hstart x hx hgood
      have h := Finset.single_le_sum (f:=fun p => if x∈U p then (1 : ℝ) else 0)
        (fun p _ => by split_ifs <;> norm_num) hq
      simpa only [errorIndicator,if_neg hgood,if_pos hxq] using h
  have hpoint' (x : Point 2) (hx : x∈T) :
      errorIndicator A f upper (x*central 2 k)≤∑q∈S,if x*central 2 k∈U q then (1 : ℝ) else 0 := by
    by_cases hgood : x*central 2 k∈A ↔ orientedGraphPhase upper f (x*central 2 k)
    · simp only [errorIndicator,if_pos hgood]
      positivity
    · obtain ⟨q,hq,hxq⟩ := hend x hx hgood
      have h := Finset.single_le_sum (f:=fun p => if x*central 2 k∈U p then (1 : ℝ) else 0)
        (fun p _ => by split_ifs <;> norm_num) hq
      simpa only [errorIndicator,if_neg hgood,if_pos hxq] using h
  calc
    _≤∑x∈T,(|epigraphIndicator (roundedGraph f) (x*central 2 k)-epigraphIndicator (roundedGraph f) x|+
        (∑q∈S,if x∈U q then (1 : ℝ) else 0)+(∑q∈S,if x*central 2 k∈U q then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro x hx
      have h := cut_graph_point_comparison A f upper x (x*central 2 k)
      exact h.trans (add_le_add (add_le_add le_rfl (hpoint x hx)) (hpoint' x hx))
    _=localGraphPerimeter (roundedGraph f) T k+∑q∈S,errorIncidence T (U q) (central 2 k) := by
      simp only [localGraphPerimeter,errorIncidence,Finset.sum_add_distrib]
      have h0 : (∑x∈T,∑q∈S,if x∈U q then (1 : ℝ) else 0)=
          ∑q∈S,∑x∈T,if x∈U q then (1 : ℝ) else 0 := Finset.sum_comm
      have h1 : (∑x∈T,∑q∈S,if x*central 2 k∈U q then (1 : ℝ) else 0)=
          ∑q∈S,∑x∈T,if x*central 2 k∈U q then (1 : ℝ) else 0 := Finset.sum_comm
      rw [h0,h1]
      ring

end
end RicciVerification.L1GraphErrorIncidence

#print axioms RicciVerification.L1GraphErrorIncidence.errorIndicator
#print axioms RicciVerification.L1GraphErrorIncidence.errorIndicator_nonneg
#print axioms RicciVerification.L1GraphErrorIncidence.cut_graph_point_comparison
#print axioms RicciVerification.L1GraphErrorIncidence.errorIncidence
#print axioms RicciVerification.L1GraphErrorIncidence.errorIncidence_nonneg
#print axioms RicciVerification.L1GraphErrorIncidence.errorIncidence_volume
#print axioms RicciVerification.L1GraphErrorIncidence.errorIncidence_zero
#print axioms RicciVerification.L1GraphErrorIncidence.local_cut_graph_error_cover
