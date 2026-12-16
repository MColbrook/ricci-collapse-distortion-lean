module

public import RicciVerification.L1GraphLeftTranslation
public import RicciVerification.L1HierarchyProfileCover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Genuine translated local graph profiles are paid by the checked graph theorem.
Author: primary Codex AI. Reuses the separately credited exact vertical fiber
count, real-height rounding, polygon graph estimate, source word bounds and
left graph translation. Canonical finite sums/images, Euclidean norm order,
casts and kernel algebra retain pinned Lean/Mathlib Apache2 notices.
Every local epigraph edge belongs to its ACTUAL finite threshold fiber;
finite counting dominates the local profile by the existing graph perimeter.
Source word bounds put its H3 projection in radius12R. Exact translated strict
epigraph membership then gives a uniform R^5 estimate at EVERY lattice center,
without an origin-dependent constant or an assumed isometry/net covariance.
This is an actual graph estimate, not a graph approximation or NY premise. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1LocalTranslatedGraphProfile
noncomputable section
open Lattice L1Perimeter HilbertVertical L1GraphLeftTranslation L1ResolvedBoundaryGraph
open L1HierarchyProfileCover
attribute [local instance] Classical.propDecidable

def localGraphPerimeter (f : Point 1 → ℤ → ℤ) (T : Finset (Point 2)) (t : ℤ) : ℝ :=
  ∑q∈T,|epigraphIndicator f (q*central 2 t)-epigraphIndicator f q|

def localGraphVector (f : Point 1 → ℤ → ℤ) (T : Finset (Point 2)) (K : ℕ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k => localGraphPerimeter f T ((k.val+1 : ℕ) : ℤ)/((k.val+1 : ℕ) : ℝ))

theorem epigraph_difference_le_one (f : Point 1 → ℤ → ℤ) (q : Point 2) (t : ℤ) :
    |epigraphIndicator f (q*central 2 t)-epigraphIndicator f q|≤1 := by
  by_cases hq : q∈intrinsicEpigraph f <;> by_cases ht : q*central 2 t∈intrinsicEpigraph f <;>
    norm_num [epigraphIndicator,hq,ht]

theorem localGraphPerimeter_le (f : Point 1 → ℤ → ℤ) (T : Finset (Point 2))
    (S : Finset (Point 1×ℤ)) (hproj : ∀q∈T,(sliceBase q,q.y 1)∈S) (t : ℤ) :
    localGraphPerimeter f T t≤graphVerticalPerimeter f S t := by
  let U : Point 1×ℤ → Finset (Point 2) := fun b =>
    (verticalBoundaryFiber f b.1 b.2 t).image (fun x => slicePoint b.1 b.2 x)
  have hcover (q : Point 2) (hq : q∈T)
      (hne : |epigraphIndicator f (q*central 2 t)-epigraphIndicator f q|≠0) :
      ∃b∈S,q∈U b := by
    have he := epigraph_vertical_difference f (sliceBase q) (q.y 1) (q.x 1) t
    rw [slicePoint_reconstruct] at he
    have hm : q.x 1∈verticalBoundaryFiber f (sliceBase q) (q.y 1) t := by
      by_contra h
      rw [if_neg h] at he
      exact hne he
    exact ⟨(sliceBase q,q.y 1),hproj q hq,
      Finset.mem_image.mpr ⟨q.x 1,hm,slicePoint_reconstruct q⟩⟩
  have h := finite_cover_nonzero_sum T S U
    (fun q => |epigraphIndicator f (q*central 2 t)-epigraphIndicator f q|)
    (fun _ => abs_nonneg _) hcover
  apply h.trans
  unfold graphVerticalPerimeter
  apply Finset.sum_le_sum
  intro b _
  have hc : ((U b).card : ℝ)≤((verticalBoundaryFiber f b.1 b.2 t).card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  calc
    _≤∑_q∈U b,(1 : ℝ) := Finset.sum_le_sum (fun q _ => epigraph_difference_le_one f q t)
    _=((U b).card : ℝ) := by simp
    _≤_ := hc

theorem localGraphVector_le (f : Point 1 → ℤ → ℤ) (T : Finset (Point 2))
    (S : Finset (Point 1×ℤ)) (hproj : ∀q∈T,(sliceBase q,q.y 1)∈S) (K : ℕ) :
    ‖localGraphVector f T K‖≤‖graphVerticalVector f S K‖ := by
  apply finite_ltwo_norm_mono
  · intro k
    simp only [localGraphVector,PiLp.toLp_apply,localGraphPerimeter]
    positivity
  · intro k
    simp only [localGraphVector,graphVerticalVector,PiLp.toLp_apply]
    exact div_le_div_of_nonneg_right (localGraphPerimeter_le f T S hproj _) (Nat.cast_nonneg _)

theorem graphVector_norm_mono (f : Point 1 → ℤ → ℤ) (S : Finset (Point 1×ℤ))
    {K N : ℕ} (hKN : K≤N) : ‖graphVerticalVector f S K‖≤‖graphVerticalVector f S N‖ := by
  have hsub : Finset.Ioc 0 K⊆Finset.Ioc 0 N := by
    intro k hk
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hk).1,(Finset.mem_Ioc.mp hk).2.trans hKN⟩
  have hs : ‖graphVerticalVector f S K‖^2≤‖graphVerticalVector f S N‖^2 := by
    rw [graphVerticalVector_norm_sq,graphVerticalVector_norm_sq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem slice_projection_word_ball {q : Point 2} {R : ℕ} (hR : 1≤R)
    (hq : q∈wordBall 2 R) :
    (sliceBase q,q.y 1)∈(ballFinset 1 (12*R)).product (Finset.Icc (-(12*R : ℤ)) (12*R : ℤ)) := by
  have hb := wordBall_coordinate_bounds hq
  have hx (j : Fin 1) : ((sliceBase q).x j).natAbs≤R := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,sliceBase] using hb.1 (0 : Fin 2)
  have hy (j : Fin 1) : ((sliceBase q).y j).natAbs≤R := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,sliceBase] using hb.2.1 (0 : Fin 2)
  have hz : (sliceBase q).z.natAbs≤R^2 := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,sliceBase,Nat.cast_pow] using hb.2.2
  have hbase := coordinate_box_mem_wordBall (0 : Fin 1) R (sliceBase q) hx hy hz
  apply Finset.mem_product.mpr
  constructor
  · apply mem_ballFinset.mpr
    exact wordBall_mono (by omega : 2*1*R+8*R+2≤12*R) hbase
  · have hlast := abs_le.mp (hb.2.1 (1 : Fin 2))
    apply Finset.mem_Icc.mpr
    constructor <;> nlinarith [show (0 : ℤ)≤R by positivity]

theorem translated_indicator (a q : Point 2) (f : HeisenbergPoint 1 → ℝ → ℝ) :
    epigraphIndicator (roundedGraph (latticeGraph (translatedGraph (realify a) f))) q=
      epigraphIndicator (roundedGraph (latticeGraph f)) (a*q) := by
  have hiff : q∈intrinsicEpigraph (roundedGraph (latticeGraph (translatedGraph (realify a) f))) ↔
      a*q∈intrinsicEpigraph (roundedGraph (latticeGraph f)) := by
    rw [←realHeightEpigraph_eq_rounded,←realHeightEpigraph_eq_rounded]
    exact translated_epigraph a q f
  by_cases hq : q∈intrinsicEpigraph (roundedGraph (latticeGraph (translatedGraph (realify a) f)))
  · simp only [epigraphIndicator,if_pos hq,if_pos (hiff.mp hq)]
  · have ha : a*q∉intrinsicEpigraph (roundedGraph (latticeGraph f)) := fun h => hq (hiff.mpr h)
    simp only [epigraphIndicator,if_neg hq,if_neg ha]

theorem localGraphVector_left (a : Point 2) (f : HeisenbergPoint 1 → ℝ → ℝ) (R K : ℕ) :
    localGraphVector (roundedGraph (latticeGraph f)) (leftWordBall a R) K=
      localGraphVector (roundedGraph (latticeGraph (translatedGraph (realify a) f))) (wordBallFinset 2 R) K := by
  apply PiLp.ext
  intro k
  simp only [localGraphVector,PiLp.toLp_apply]
  congr 1
  simp only [localGraphPerimeter,leftWordBall,Finset.sum_map,Equiv.toEmbedding_apply,Equiv.coe_mulLeft]
  apply Finset.sum_congr rfl
  intro q _
  rw [mul_assoc,←translated_indicator a (q*central 2 ((k.val+1 : ℕ) : ℤ)) f,
    ←translated_indicator a q f]

/-- Uniform at every actual lattice center; the factor does not depend on its coordinates. -/
theorem full_graph_local_bound {lam : ℝ} (hlam0 : 0≤lam) (hlam : lam<1)
    (f : HeisenbergPoint 1 → ℝ → ℝ) (hf : FullPolygonSlope lam f)
    (a : Point 2) {R K : ℕ} (hR : 1≤R) (hK : K≤R^2) :
    ‖localGraphVector (roundedGraph (latticeGraph f)) (leftWordBall a R) K‖≤
      (12 : ℝ)^5*graphPerimeterConstant*(R : ℝ)^5/(1-lam) := by
  rw [localGraphVector_left]
  let F := latticeGraph (translatedGraph (realify a) f)
  have hF := hasRealPolygonSlope_lattice _ (fullPolygonSlope_translated f hf (realify a))
  have hproj (q : Point 2) (hq : q∈wordBallFinset 2 R) :=
    slice_projection_word_ball hR ((mem_wordBallFinset q).mp hq)
  have hloc := localGraphVector_le (roundedGraph F) (wordBallFinset 2 R)
    ((ballFinset 1 (12*R)).product (Finset.Icc (-(12*R : ℤ)) (12*R : ℤ))) hproj K
  have hKN : K≤(12*R)^2 := hK.trans (Nat.pow_le_pow_left (by omega) 2)
  have hmono := graphVector_norm_mono (roundedGraph F)
    ((ballFinset 1 (12*R)).product (Finset.Icc (-(12*R : ℤ)) (12*R : ℤ))) hKN
  have hb := real_polygon_graph_perimeter_bound hlam0 hlam hF (hR:=show 1≤12*R by omega)
  exact (hloc.trans hmono).trans (hb.trans_eq (by push_cast;ring))

end
end RicciVerification.L1LocalTranslatedGraphProfile

#print axioms RicciVerification.L1LocalTranslatedGraphProfile.localGraphPerimeter
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.localGraphVector
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.epigraph_difference_le_one
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.localGraphPerimeter_le
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.localGraphVector_le
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.graphVector_norm_mono
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.slice_projection_word_ball
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.translated_indicator
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.localGraphVector_left
#print axioms RicciVerification.L1LocalTranslatedGraphProfile.full_graph_local_bound
