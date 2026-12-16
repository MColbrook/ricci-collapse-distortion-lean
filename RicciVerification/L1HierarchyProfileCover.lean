module

public import RicciVerification.L1BandProfileBounds
public import RicciVerification.L1WordBallOverlap
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Actual finite hierarchy profiles cover every local vertical cut profile.
Author: primary Codex AI. Reuses separately credited actual boundary labels,
scale-band/first-crossing cover, finite cut-vector definitions and canonical
nonnegative finite sums and Euclidean norm order (pinned Apache2 notices).
Every positive central shift up to the top squared radius is assigned its
proved unique16-adic band. Actual cut edge starts, including exterior starts,
are covered by true radius15r neighborhoods of actual LOCAL boundary labels.
Consequently the original finite profile is dominated by the sum of actual
node-band vectors. No profile cover or Carleson/graph estimate is assumed.
This is a proved decomposition; applying the final good/bad/region budgets
remains separate. The explicit boundary trim R+10r_top is retained. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.L1HierarchyProfileCover
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1ScaleBandBoundaryCover L1BandProfileBounds L1MacroscopicChargePacking
attribute [local instance] Classical.propDecidable

theorem finite_cover_nonzero_sum {X I : Type*} [DecidableEq X] [DecidableEq I]
    (T : Finset X) (S : Finset I) (U : I → Finset X) (f : X → ℝ)
    (hf : ∀x,0≤f x) (hcover : ∀x∈T,f x≠0 →∃i∈S,x∈U i) :
    (∑x∈T,f x)≤∑i∈S,∑x∈U i,f x := by
  have hp (x : X) (hx : x∈T) : f x≤∑i∈S,if x∈U i then f x else 0 := by
    by_cases hz : f x=0
    · rw [hz]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
    · obtain ⟨i,hi,hxi⟩ := hcover x hx hz
      have h := Finset.single_le_sum (f:=fun j => if x∈U j then f x else 0)
        (fun j _ => by split_ifs;exact hf x;exact le_rfl) hi
      simpa only [if_pos hxi] using h
  calc
    _≤∑x∈T,∑i∈S,if x∈U i then f x else 0 := Finset.sum_le_sum hp
    _=∑i∈S,∑x∈T,if x∈U i then f x else 0 := Finset.sum_comm
    _≤∑i∈S,∑x∈U i,f x := by
      apply Finset.sum_le_sum
      intro i _
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => (Finset.mem_filter.mp hx).2) (fun x _ _ => hf x)

theorem actual_scale_perimeter_cover (A : Finset (Point 2)) (parent : Point 2)
    (R T j k : ℕ) (hj : j≤T) (hk : InBand j k) :
    rightLocalCutPerimeter A (leftWordBall parent R) (central 2 (k : ℤ))≤
      ∑a∈innerNet (actualBoundaryStarts A parent (R+10*innerRadius T)) j,
        rightLocalCutPerimeter A (leftWordBall a (15*innerRadius j)) (central 2 (k : ℤ)) := by
  apply finite_cover_nonzero_sum (leftWordBall parent R)
    (innerNet (actualBoundaryStarts A parent (R+10*innerRadius T)) j)
    (fun a => leftWordBall a (15*innerRadius j))
    (fun x => |cutIndicator A (x*central 2 (k : ℤ))-cutIndicator A x|)
    (fun _ => abs_nonneg _) ?_
  intro x hx hne
  have hd : ¬(x∈A ↔ x*central 2 (k : ℤ)∈A) := by
    intro he
    apply hne
    by_cases hA : x∈A
    · simp only [cutIndicator,if_pos hA,if_pos (he.mp hA),sub_self,abs_zero]
    · have hB : x*central 2 (k : ℤ)∉A := fun h => hA (he.mpr h)
      simp only [cutIndicator,if_neg hA,if_neg hB,sub_self,abs_zero]
  exact actual_band_node_cover A parent x R T j k hx hj hk hd

theorem sum_vector_apply_general (K : ℕ) (S : Finset CellTag)
    (F : CellTag → EuclideanSpace ℝ (Fin K)) (k : Fin K) :
    (∑v∈S,F v) k=∑v∈S,F v k := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,PiLp.zero_apply]
  | @insert v S hv ih => simp only [Finset.sum_insert hv,PiLp.add_apply,ih]

/-- The finite boundary hierarchy is constructed in the actual enlarged parent ball. -/
theorem actual_hierarchy_profile_cover (A : Finset (Point 2)) (parent : Point 2)
    (R T K : ℕ) (hK : K≤(innerRadius T)^2) :
    ‖localCutVerticalVector A (leftWordBall parent R) K‖≤
      ‖∑v∈hierarchyNodes (actualBoundaryStarts A parent (R+10*innerRadius T)) T,
        bandVector A 15 v K‖ := by
  let B := actualBoundaryStarts A parent (R+10*innerRadius T)
  apply finite_ltwo_norm_mono _ _ (localCutVerticalVector_nonneg A _ K)
  intro k
  obtain ⟨j,hj,hband⟩ := exists_band (show 1≤k.val+1 by omega)
    ((show k.val+1≤K by omega).trans hK)
  have hp := actual_scale_perimeter_cover A parent R T j (k.val+1) hj hband
  have hdiv := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (k.val+1))
  have hlevel : localCutVerticalVector A (leftWordBall parent R) K k≤
      ∑a∈innerNet B j,bandVector A 15 (j,a) K k := by
    simpa only [bandVector,PiLp.toLp_apply,hband,ite_true,localCutVerticalVector,
      Finset.sum_div] using hdiv
  have himage : (∑v∈(innerNet B j).image (fun a => (j,a)),bandVector A 15 v K k)=
      ∑a∈innerNet B j,bandVector A 15 (j,a) K k := by
    rw [Finset.sum_image]
    intro a _ b _ he
    exact congrArg Prod.snd he
  have hsub : (innerNet B j).image (fun a => (j,a))⊆hierarchyNodes B T := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact (mem_hierarchyNodes B T j a).mpr ⟨hj,ha⟩
  calc
    _≤∑a∈innerNet B j,bandVector A 15 (j,a) K k := hlevel
    _=∑v∈(innerNet B j).image (fun a => (j,a)),bandVector A 15 v K k := himage.symm
    _≤∑v∈hierarchyNodes B T,bandVector A 15 v K k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => bandVector_nonneg A 15 v K k)
    _=(∑v∈hierarchyNodes B T,bandVector A 15 v K) k :=
      (sum_vector_apply_general K _ _ k).symm

end
end RicciVerification.L1HierarchyProfileCover

#print axioms RicciVerification.L1HierarchyProfileCover.finite_cover_nonzero_sum
#print axioms RicciVerification.L1HierarchyProfileCover.actual_scale_perimeter_cover
#print axioms RicciVerification.L1HierarchyProfileCover.sum_vector_apply_general
#print axioms RicciVerification.L1HierarchyProfileCover.actual_hierarchy_profile_cover
