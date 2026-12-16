module

public import RicciVerification.SnowflakeFeatures
public import RicciVerification.SnowflakeWeights
public import RicciVerification.SnowflakeSeries

/-! The actual convergent coordinate series for a constructive Assouad map.
Every scale feature comes from the proved finite-cover construction. The
integer-indexed coordinate series is genuinely summable whenever the two
explicit geometric ratios are below one. Euclidean distortion estimates
are separate statements, not assumed in these definitions. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
variable {X : Type*} [MetricSpace X] {N : ℕ}

/-- Actual scale features chosen from the proved finite-cover theorem. -/
def scaleFeature (hcover : HasHalfBallCovers (X := X) N) (j : ℤ) :
    Fin (N^5+1) → X → ℝ :=
  Classical.choose (exists_scale_features hcover (dyadicScale_pos j))

theorem scaleFeature_bounds (hcover : HasHalfBallCovers (X := X) N)
    (j : ℤ) (i : Fin (N^5+1)) (x : X) :
    0 ≤ scaleFeature hcover j i x ∧ scaleFeature hcover j i x ≤ 2*dyadicScale j :=
  (Classical.choose_spec (exists_scale_features hcover (dyadicScale_pos j))).1 i x

theorem scaleFeature_lipschitz (hcover : HasHalfBallCovers (X := X) N)
    (j : ℤ) (i : Fin (N^5+1)) : LipschitzWith 1 (scaleFeature hcover j i) :=
  (Classical.choose_spec (exists_scale_features hcover (dyadicScale_pos j))).2.1 i

theorem scaleFeature_separates (hcover : HasHalfBallCovers (X := X) N)
    (j : ℤ) (x y : X) (hlo : 4*dyadicScale j ≤ dist x y)
    (hhi : dist x y ≤ 8*dyadicScale j) :
    ∃ i, dyadicScale j < |scaleFeature hcover j i x-scaleFeature hcover j i y| :=
  (Classical.choose_spec (exists_scale_features hcover (dyadicScale_pos j))).2.2 x y hlo hhi

/-- A weighted feature anchored at a genuine base point. -/
def weightedFeature (hcover : HasHalfBallCovers (X := X) N) (α : ℝ)
    (o : X) (j : ℤ) (i : Fin (N^5+1)) (x : X) : ℝ :=
  dyadicScale j^(α-1)*(scaleFeature hcover j i x-scaleFeature hcover j i o)

theorem weightedFeature_abs_le_amplitude (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (i : Fin (N^5+1)) (x : X) :
    |weightedFeature hcover α o j i x| ≤ 2*dyadicScale j^α := by
  have hw : 0 ≤ dyadicScale j^(α-1) := Real.rpow_nonneg (dyadicScale_pos j).le _
  have hx := scaleFeature_bounds hcover j i x
  have ho := scaleFeature_bounds hcover j i o
  have hb : |scaleFeature hcover j i x-scaleFeature hcover j i o| ≤ 2*dyadicScale j :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [weightedFeature,abs_mul,abs_of_nonneg hw]
  calc
    _ ≤ dyadicScale j^(α-1)*(2*dyadicScale j) := mul_le_mul_of_nonneg_left hb hw
    _ = 2*(dyadicScale j^(α-1)*dyadicScale j) := by ring
    _ = _ := by rw [dyadicScale_mul_weight]

theorem weightedFeature_abs_le_dist (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (i : Fin (N^5+1)) (x : X) :
    |weightedFeature hcover α o j i x| ≤ dyadicScale j^(α-1)*dist x o := by
  have hw : 0 ≤ dyadicScale j^(α-1) := Real.rpow_nonneg (dyadicScale_pos j).le _
  have hb : |scaleFeature hcover j i x-scaleFeature hcover j i o| ≤ dist x o := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
      (scaleFeature_lipschitz hcover j i).dist_le_mul x o
  rw [weightedFeature,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left hb hw

/-- The actual term of a residue-class coordinate; j is its representative. -/
def phaseTerm (hcover : HasHalfBallCovers (X := X) N) (α : ℝ)
    (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x : X) (k : ℤ) : ℝ :=
  weightedFeature hcover α o (j+(L : ℤ)*k) i x

theorem phaseTerm_positive_le (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x : X) (n : ℕ) :
    |phaseTerm hcover α o j L i x ((n : ℤ)+1)| ≤
      (2*dyadicScale j^α)*fineRatio α L^(n+1) := by
  have hidx : j+(L : ℤ)*((n : ℤ)+1) = j+((L*(n+1) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [phaseTerm,hidx]
  calc
    _ ≤ 2*dyadicScale (j+((L*(n+1) : ℕ) : ℤ))^α :=
      weightedFeature_abs_le_amplitude hcover α o _ i x
    _ = _ := by rw [dyadicAlpha_add,dyadicAlpha_nat_mul]; ring

theorem phaseTerm_negative_le (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x : X) (n : ℕ) :
    |phaseTerm hcover α o j L i x (-((n : ℤ)+1))| ≤
      (dist x o*dyadicScale j^(α-1))*coarseRatio α L^(n+1) := by
  have hidx : j+(L : ℤ)*(-((n : ℤ)+1)) = j-((L*(n+1) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [phaseTerm,hidx]
  calc
    _ ≤ dyadicScale (j-((L*(n+1) : ℕ) : ℤ))^(α-1)*dist x o :=
      weightedFeature_abs_le_dist hcover α o _ i x
    _ = _ := by rw [coarse_weighted_scale]; ring

/-- The actual integer series is summable; no arbitrary default value of tsum
is used in the intended parameter regime. -/
theorem phaseTerm_summable (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x : X)
    (hq : fineRatio α L < 1) (ht : coarseRatio α L < 1) :
    Summable (phaseTerm hcover α o j L i x) :=
  (two_sided_geometric_control (phaseTerm hcover α o j L i x)
    (Real.rpow_nonneg (by norm_num) _) hq (Real.rpow_nonneg (by norm_num) _) ht
    (phaseTerm_positive_le hcover α o j L i x)
    (phaseTerm_negative_le hcover α o j L i x)).1

/-- One actual convergent coordinate of the finite-dimensional map. -/
def phaseFeature (hcover : HasHalfBallCovers (X := X) N) (α : ℝ)
    (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x : X) : ℝ :=
  ∑' k : ℤ, phaseTerm hcover α o j L i x k

theorem phaseFeature_basepoint (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) :
    phaseFeature hcover α o j L i o = 0 := by
  simp [phaseFeature,phaseTerm,weightedFeature]

/-- Subtracting the actual coordinate sums cancels the anchor exactly. -/
theorem phaseFeature_sub (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x y : X)
    (hq : fineRatio α L < 1) (ht : coarseRatio α L < 1) :
    phaseFeature hcover α o j L i x-phaseFeature hcover α o j L i y =
      phaseFeature hcover α y j L i x := by
  unfold phaseFeature
  rw [← (phaseTerm_summable hcover α o j L i x hq ht).tsum_sub
    (phaseTerm_summable hcover α o j L i y hq ht)]
  apply tsum_congr
  intro k
  unfold phaseTerm weightedFeature
  ring

end
end RicciVerification.Snowflake
