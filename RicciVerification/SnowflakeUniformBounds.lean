module

public import RicciVerification.SnowflakePhaseBounds
public import RicciVerification.SnowflakeResidues

/-! Uniform quantitative bounds on the actual finite family of convergent
Assouad coordinate series. The constants depend only on the chosen period,
not on a point, a distance, or the metric space. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section
variable {X : Type*} [MetricSpace X] {N : ℕ}

theorem phaseFeature_upper_at_scale (hcover : HasHalfBallCovers (X := X) N)
    (α : ℝ) (j : ℤ) (L : ℕ) (i : Fin (N^5+1)) (x y : X)
    (hq : fineRatio α L ≤ 1/100) (ht : coarseRatio α L ≤ 1/100)
    (hhi : dist x y ≤ 8*dyadicScale j) :
    |phaseFeature hcover α y j L i x| ≤ 3*dyadicScale j^α := by
  have hw : 0 < dyadicScale j^(α-1) := Real.rpow_pos_of_pos (dyadicScale_pos j) _
  have hR : 0 < dyadicScale j^α := Real.rpow_pos_of_pos (dyadicScale_pos j) _
  have hB : dist x y*dyadicScale j^(α-1) ≤ 8*dyadicScale j^α := by
    calc
      _ ≤ (8*dyadicScale j)*dyadicScale j^(α-1) := mul_le_mul_of_nonneg_right hhi hw.le
      _ = 8*(dyadicScale j^(α-1)*dyadicScale j) := by ring
      _ = _ := by rw [dyadicScale_mul_weight]
  have he := phaseFeature_error hcover α y j L i x (by linarith) (by linarith)
  have hsmall := geometric_tail_small hR.le (mul_nonneg dist_nonneg hw.le) hB
    (Real.rpow_nonneg (by norm_num) _) hq (Real.rpow_nonneg (by norm_num) _) ht
  have herr := he.trans hsmall
  have ha := weightedFeature_abs_le_amplitude hcover α y j i x
  have htri := abs_add_le (weightedFeature hcover α y j i x)
    (phaseFeature hcover α y j L i x-weightedFeature hcover α y j i x)
  rw [show weightedFeature hcover α y j i x+
      (phaseFeature hcover α y j L i x-weightedFeature hcover α y j i x) =
        phaseFeature hcover α y j L i x by ring] at htri
  nlinarith

/-- Every actual residue coordinate has a uniform alpha-Hölder upper bound. -/
theorem phaseFeature_upper (hcover : HasHalfBallCovers (X := X) N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {L : ℕ} (hL : 1 ≤ L)
    (i : Fin (N^5+1)) (l : Fin L) (x y : X) (hd : 0 < dist x y)
    (hq : fineRatio α L ≤ 1/100) (ht : coarseRatio α L ≤ 1/100) :
    |phaseFeature hcover α y (l.val : ℤ) L i x| ≤ 3*(2 : ℝ)^L*(dist x y)^α := by
  obtain ⟨k,hlo,hhi⟩ := exists_residue_scale hL hd l
  let j : ℤ := (l.val : ℤ)+(L : ℤ)*k
  have hC0 : 0 ≤ (2 : ℝ)^L := pow_nonneg (by norm_num) L
  have hC1 : 1 ≤ (2 : ℝ)^L := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) L
    simpa only [one_pow] using h
  have hCp : ((2 : ℝ)^L)^α ≤ (2 : ℝ)^L := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC1 hα1.le
  have hpow : dyadicScale j^α ≤ (2 : ℝ)^L*(dist x y)^α := by
    calc
      _ ≤ ((2 : ℝ)^L*dist x y)^α := Real.rpow_le_rpow (dyadicScale_pos j).le hhi hα0.le
      _ = ((2 : ℝ)^L)^α*(dist x y)^α := Real.mul_rpow hC0 hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hCp (Real.rpow_nonneg hd.le _)
  have hband : dist x y ≤ 8*dyadicScale j := by linarith
  have hu := phaseFeature_upper_at_scale hcover α j L i x y hq ht hband
  have hshift := phaseFeature_shift hcover α y (l.val : ℤ) L i x k
  change phaseFeature hcover α y j L i x = _ at hshift
  rw [← hshift]
  nlinarith

/-- Some actual finite-residue coordinate has a uniform lower alpha-power bound. -/
theorem exists_phaseFeature_lower (hcover : HasHalfBallCovers (X := X) N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {L : ℕ} (hL : 1 ≤ L)
    (x y : X) (hd : 0 < dist x y)
    (hq : fineRatio α L ≤ 1/100) (ht : coarseRatio α L ≤ 1/100) :
    ∃ (i : Fin (N^5+1)) (l : Fin L),
      (dist x y)^α/16 ≤ |phaseFeature hcover α y (l.val : ℤ) L i x| := by
  obtain ⟨j,hlo,hhi⟩ := exists_appropriate_dyadic_scale hd
  obtain ⟨i,hi⟩ := phaseFeature_lower_at_scale hcover α j L x y hq ht hlo hhi
  have hL0 : 0 < (L : ℤ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hm0 := Int.emod_nonneg j (ne_of_gt hL0)
  have hmL := Int.emod_lt_of_pos j hL0
  let l : Fin L := ⟨(j%(L : ℤ)).toNat,by omega⟩
  have hj : (l.val : ℤ)+(L : ℤ)*(j/(L : ℤ)) = j := by
    change (((j%(L : ℤ)).toNat : ℕ) : ℤ)+(L : ℤ)*(j/(L : ℤ)) = j
    rw [Int.toNat_of_nonneg hm0]
    exact Int.emod_add_mul_ediv j (L : ℤ)
  have hshift := phaseFeature_shift hcover α y (l.val : ℤ) L i x (j/(L : ℤ))
  rw [hj] at hshift
  have h8 : (8 : ℝ)^α ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hα1.le
  have hpow : (dist x y)^α ≤ 8*dyadicScale j^α := by
    calc
      _ ≤ (8*dyadicScale j)^α := Real.rpow_le_rpow dist_nonneg hhi hα0.le
      _ = (8 : ℝ)^α*dyadicScale j^α := Real.mul_rpow (by norm_num) (dyadicScale_pos j).le
      _ ≤ _ := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg (dyadicScale_pos j).le _)
  refine ⟨i,l,?_⟩
  rw [← hshift]
  nlinarith

end
end RicciVerification.Snowflake
