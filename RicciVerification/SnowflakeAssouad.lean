module

public import RicciVerification.SnowflakeEuclidean

/-! A genuine finite-dimensional Assouad embedding from explicit uniformly
finite half-ball covers. The dimension and distortion are fixed before the
metric space. The actual constructed map is injective and compares every
pair's source distance to its alpha power. This general theorem is not a
proof of the paper's separate source-manifold covering obligation. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
universe u

/-- An explicit finite upper bound, depending only on cover count and period. -/
def embeddingDistortion (N L : ℕ) : ℝ := 48*(2 : ℝ)^L*‖onesVector N L‖+1

theorem embeddingDistortion_pos (N L : ℕ) : 0 < embeddingDistortion N L := by
  unfold embeddingDistortion
  positivity

section Construction
variable {X : Type u} [MetricSpace X] {N : ℕ}

/-- The actual map into a literal finite real Euclidean space, scaled once
for every pair so that it does not contract the source snowflake distance. -/
def assouadMap (hcover : HasHalfBallCovers (X := X) N) (α : ℝ) (o : X) (L : ℕ)
    (x : X) : EuclideanSpace ℝ (Fin ((N^5+1)*L)) :=
  coordinateTargetIsometry N L ((16 : ℝ) • rawEmbedding hcover α o L x)

theorem assouadMap_dist (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (L : ℕ) (x y : X) :
    dist (assouadMap hcover α o L x) (assouadMap hcover α o L y) =
      16*‖rawEmbedding hcover α o L x-rawEmbedding hcover α o L y‖ := by
  unfold assouadMap
  rw [(coordinateTargetIsometry N L).dist_map,dist_eq_norm,← smul_sub,norm_smul]
  norm_num

/-- Actual global snowflake distance comparisons for the constructed Euclidean map. -/
theorem assouadMap_bounds (hcover : HasHalfBallCovers (X := X) N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (o : X) {L : ℕ} (hL : 1 ≤ L)
    (x y : X) (hq : fineRatio α L ≤ 1/100) (ht : coarseRatio α L ≤ 1/100) :
    (dist x y)^α ≤ dist (assouadMap hcover α o L x) (assouadMap hcover α o L y) ∧
      dist (assouadMap hcover α o L x) (assouadMap hcover α o L y) ≤
        embeddingDistortion N L*(dist x y)^α := by
  classical
  by_cases hxy : x = y
  · subst y
    simp only [dist_self,Real.zero_rpow hα0.ne',mul_zero]
    exact ⟨le_rfl,le_rfl⟩
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hl := rawEmbedding_lower hcover hα0 hα1 o hL x y hd hq ht
    have hu := rawEmbedding_upper hcover hα0 hα1 o hL x y hd hq ht
    rw [assouadMap_dist]
    constructor
    · nlinarith
    · calc
        _ ≤ 16*((3*(2 : ℝ)^L*(dist x y)^α)*‖onesVector N L‖) :=
          mul_le_mul_of_nonneg_left hu (by norm_num)
        _ = (48*(2 : ℝ)^L*‖onesVector N L‖)*(dist x y)^α := by ring
        _ ≤ embeddingDistortion N L*(dist x y)^α :=
          mul_le_mul_of_nonneg_right (by unfold embeddingDistortion; linarith)
            (Real.rpow_nonneg dist_nonneg _)

/-- Injectivity follows from actual distances, not from a surrogate embedding predicate. -/
theorem assouadMap_injective (hcover : HasHalfBallCovers (X := X) N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (o : X) {L : ℕ} (hL : 1 ≤ L)
    (hq : fineRatio α L ≤ 1/100) (ht : coarseRatio α L ≤ 1/100) :
    Function.Injective (assouadMap hcover α o L) := by
  intro x y hxy
  by_contra hne
  have hp : 0 < (dist x y)^α := Real.rpow_pos_of_pos (dist_pos.mpr hne) _
  have hl := (assouadMap_bounds hcover hα0 hα1 o hL x y hq ht).1
  rw [hxy,dist_self] at hl
  exact (not_le_of_gt hp) hl

end Construction

/-- **Assouad embedding, with a uniform finite Euclidean target.** The only
metric hypothesis is an actual uniform finite half-ball cover. The dimension
and distortion depend on that cover count and alpha, and are chosen before
all metric spaces. Empty metric spaces are included. -/
theorem assouad_embedding_uniform (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (n : ℕ) (D : ℝ), 0 < D ∧
      ∀ (X : Type u) [MetricSpace X], HasHalfBallCovers (X := X) N →
        ∃ f : X → EuclideanSpace ℝ (Fin n), Function.Injective f ∧
          ∀ x y, (dist x y)^α ≤ dist (f x) (f y) ∧
            dist (f x) (f y) ≤ D*(dist x y)^α := by
  classical
  obtain ⟨L,hL,hq,ht⟩ := exists_period_with_small_tails hα0 hα1
  change fineRatio α L ≤ 1/100 at hq
  change coarseRatio α L ≤ 1/100 at ht
  refine ⟨(N^5+1)*L,embeddingDistortion N L,embeddingDistortion_pos N L,?_⟩
  intro X _ hcover
  by_cases hX : Nonempty X
  · let o : X := Classical.choice hX
    exact ⟨assouadMap hcover α o L,
      assouadMap_injective hcover hα0 hα1 o hL hq ht,
      fun x y => assouadMap_bounds hcover hα0 hα1 o hL x y hq ht⟩
  · letI : IsEmpty X := ⟨fun x => hX ⟨x⟩⟩
    refine ⟨isEmptyElim,?_,?_⟩
    · intro x y
      exact isEmptyElim x
    · intro x y
      exact isEmptyElim x

end
end RicciVerification.Snowflake
