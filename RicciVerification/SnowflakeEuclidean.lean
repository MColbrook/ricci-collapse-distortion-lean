module

public import RicciVerification.SnowflakeUniformBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-! The actual finite Euclidean output of the Assouad coordinate construction.
The dimension is exactly (N^5+1)*L, and a standard orthonormal-basis
representation gives the literal real Euclidean Fin target. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section

abbrev CoordinateIndex (N L : ℕ) := Fin (N^5+1) × Fin L
abbrev CoordinateSpace (N L : ℕ) := EuclideanSpace ℝ (CoordinateIndex N L)

def onesVector (N L : ℕ) : CoordinateSpace N L := WithLp.toLp 2 (fun _ => 1)

/-- A direct L2 estimate retains the actual Euclidean norm. -/
theorem coordinate_norm_le (N L : ℕ) (v : CoordinateSpace N L) {B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ i, |v i| ≤ B) : ‖v‖ ≤ B*‖onesVector N L‖ := by
  have hs : ‖v‖^2 ≤ ‖B • onesVector N L‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    have hi : ‖v i‖ ≤ ‖(B • onesVector N L) i‖ := by
      simpa only [PiLp.smul_apply,onesVector,PiLp.toLp_apply,smul_eq_mul,mul_one,
        Real.norm_eq_abs,abs_of_nonneg hB] using hcoord i
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hB] using h

theorem coordinateSpace_finrank (N L : ℕ) :
    Module.finrank ℝ (CoordinateSpace N L) = (N^5+1)*L := by
  simp [CoordinateSpace,CoordinateIndex,finrank_euclideanSpace]

/-- Actual linear isometry onto literal R^((N^5+1)*L). -/
def coordinateTargetIsometry (N L : ℕ) : CoordinateSpace N L ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin ((N^5+1)*L)) :=
  ((stdOrthonormalBasis ℝ (CoordinateSpace N L)).reindex
    (finCongr (coordinateSpace_finrank N L))).repr

variable {X : Type*} [MetricSpace X] {N : ℕ}

/-- The actual finite Euclidean vector of convergent residue-coordinate series. -/
def rawEmbedding (hcover : HasHalfBallCovers (X := X) N) (α : ℝ) (o : X) (L : ℕ)
    (x : X) : CoordinateSpace N L :=
  WithLp.toLp 2 (fun i => phaseFeature hcover α o (i.2.val : ℤ) L i.1 x)

@[simp] theorem rawEmbedding_apply (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (L : ℕ) (x : X) (i : CoordinateIndex N L) :
    rawEmbedding hcover α o L x i = phaseFeature hcover α o (i.2.val : ℤ) L i.1 x := rfl

/-- The actual Euclidean difference is bounded below by the snowflake distance. -/
theorem rawEmbedding_lower (hcover : HasHalfBallCovers (X := X) N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (o : X) {L : ℕ} (hL : 1 ≤ L)
    (x y : X) (hd : 0 < dist x y)
    (hq : fineRatio α L ≤ 1/100) (ht : coarseRatio α L ≤ 1/100) :
    (dist x y)^α/16 ≤ ‖rawEmbedding hcover α o L x-rawEmbedding hcover α o L y‖ := by
  obtain ⟨i,l,hlo⟩ := exists_phaseFeature_lower hcover hα0 hα1 hL x y hd hq ht
  have he : (rawEmbedding hcover α o L x-rawEmbedding hcover α o L y) (i,l) =
      phaseFeature hcover α y (l.val : ℤ) L i x := by
    simp only [PiLp.sub_apply,rawEmbedding_apply]
    exact phaseFeature_sub hcover α o _ L i x y (by linarith) (by linarith)
  have hc : |phaseFeature hcover α y (l.val : ℤ) L i x| ≤
      ‖rawEmbedding hcover α o L x-rawEmbedding hcover α o L y‖ := by
    simpa only [he,Real.norm_eq_abs] using
      PiLp.norm_apply_le (rawEmbedding hcover α o L x-rawEmbedding hcover α o L y) (i,l)
  exact hlo.trans hc

/-- The actual Euclidean difference has a uniform snowflake upper bound. -/
theorem rawEmbedding_upper (hcover : HasHalfBallCovers (X := X) N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (o : X) {L : ℕ} (hL : 1 ≤ L)
    (x y : X) (hd : 0 < dist x y)
    (hq : fineRatio α L ≤ 1/100) (ht : coarseRatio α L ≤ 1/100) :
    ‖rawEmbedding hcover α o L x-rawEmbedding hcover α o L y‖ ≤
      (3*(2 : ℝ)^L*(dist x y)^α)*‖onesVector N L‖ := by
  apply coordinate_norm_le N L _ (by positivity)
  intro i
  simp only [PiLp.sub_apply,rawEmbedding_apply]
  rw [phaseFeature_sub hcover α o _ L i.1 x y (by linarith) (by linarith)]
  exact phaseFeature_upper hcover hα0 hα1 hL i.1 i.2 x y hd hq ht

end
end RicciVerification.Snowflake
