module

public import RicciVerification.SnowflakeMap
public import RicciVerification.SnowflakeSeriesError

/-! Quantitative error and lower bounds for the actual Assouad coordinate
series, and exact periodic recentering by an integer-index equivalence. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
variable {X : Type*} [MetricSpace X] {N : ℕ}

theorem phaseFeature_error (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x : X)
    (hq : fineRatio α L < 1) (ht : coarseRatio α L < 1) :
    |phaseFeature hcover α o j L i x-weightedFeature hcover α o j i x| ≤
      (2*dyadicScale j^α)*fineRatio α L/(1-fineRatio α L)+
      (dist x o*dyadicScale j^(α-1))*coarseRatio α L/(1-coarseRatio α L) := by
  have h := (two_sided_geometric_error (phaseTerm hcover α o j L i x)
    (Real.rpow_nonneg (by norm_num) _) hq (Real.rpow_nonneg (by norm_num) _) ht
    (phaseTerm_positive_le hcover α o j L i x)
    (phaseTerm_negative_le hcover α o j L i x)).2
  simpa only [phaseFeature,phaseTerm,mul_zero,add_zero,fineRatio,coarseRatio] using h

/-- The selected period gives an explicit quarter-sized total tail. -/
theorem geometric_tail_small {q t R B : ℝ} (hR : 0 ≤ R) (hB0 : 0 ≤ B)
    (hB : B ≤ 8*R) (hq0 : 0 ≤ q) (hq : q ≤ 1/100)
    (ht0 : 0 ≤ t) (ht : t ≤ 1/100) :
    (2*R)*q/(1-q)+B*t/(1-t) ≤ R/4 := by
  have hqf : q/(1-q) ≤ 1/99 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have htf : t/(1-t) ≤ 1/99 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have h1 : (2*R)*q/(1-q) ≤ (2*R)/99 := by
    calc
      _ = (2*R)*(q/(1-q)) := by ring
      _ ≤ (2*R)*(1/99) := mul_le_mul_of_nonneg_left hqf (by linarith)
      _ = _ := by ring
  have h2 : B*t/(1-t) ≤ B/99 := by
    calc
      _ = B*(t/(1-t)) := by ring
      _ ≤ B*(1/99) := mul_le_mul_of_nonneg_left htf hB0
      _ = _ := by ring
  nlinarith

/-- The actual series with a representative shifted by a period is identical. -/
theorem phaseFeature_shift (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (o : X) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x : X) (k0 : ℤ) :
    phaseFeature hcover α o (j+(L : ℤ)*k0) L i x =
      phaseFeature hcover α o j L i x := by
  unfold phaseFeature
  calc
    _ = ∑' k : ℤ, phaseTerm hcover α o j L i x (k0+k) := by
      apply tsum_congr
      intro k
      unfold phaseTerm
      congr 1
      ring
    _ = _ := (Equiv.addLeft k0).tsum_eq (phaseTerm hcover α o j L i x)

/-- One actual coordinate detects any pair in the selected dyadic feature band. -/
theorem phaseFeature_lower_at_scale (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (j : ℤ) (L : ℕ) (x y : X)
    (hq : fineRatio α L ≤ 1/100) (ht : coarseRatio α L ≤ 1/100)
    (hlo : 4*dyadicScale j ≤ dist x y) (hhi : dist x y ≤ 8*dyadicScale j) :
    ∃ i : Fin (N^5+1), dyadicScale j^α/2 ≤ |phaseFeature hcover α y j L i x| := by
  obtain ⟨i,hi⟩ := scaleFeature_separates hcover j x y hlo hhi
  have hw : 0 < dyadicScale j^(α-1) := Real.rpow_pos_of_pos (dyadicScale_pos j) _
  have hR : 0 < dyadicScale j^α := Real.rpow_pos_of_pos (dyadicScale_pos j) _
  have hm : dyadicScale j^α < |weightedFeature hcover α y j i x| := by
    rw [weightedFeature,abs_mul,abs_of_pos hw]
    calc
      _ = dyadicScale j^(α-1)*dyadicScale j := (dyadicScale_mul_weight α j).symm
      _ < _ := mul_lt_mul_of_pos_left hi hw
  have hB : dist x y*dyadicScale j^(α-1) ≤ 8*dyadicScale j^α := by
    calc
      _ ≤ (8*dyadicScale j)*dyadicScale j^(α-1) := mul_le_mul_of_nonneg_right hhi hw.le
      _ = 8*(dyadicScale j^(α-1)*dyadicScale j) := by ring
      _ = _ := by rw [dyadicScale_mul_weight]
  have he := phaseFeature_error hcover α y j L i x (by linarith) (by linarith)
  have hsmall := geometric_tail_small hR.le (mul_nonneg dist_nonneg hw.le) hB
    (Real.rpow_nonneg (by norm_num) _) hq (Real.rpow_nonneg (by norm_num) _) ht
  have herr := he.trans hsmall
  have htri := abs_add_le (phaseFeature hcover α y j L i x)
    (weightedFeature hcover α y j i x-phaseFeature hcover α y j L i x)
  rw [show phaseFeature hcover α y j L i x+
      (weightedFeature hcover α y j i x-phaseFeature hcover α y j L i x) =
        weightedFeature hcover α y j i x by ring,abs_sub_comm] at htri
  exact ⟨i,by nlinarith⟩

end
end RicciVerification.Snowflake
