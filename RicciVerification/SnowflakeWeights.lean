module

public import RicciVerification.SnowflakeDyadic

/-! Exact real-power identities for the actual periodic Assouad series.
The fine and coarse terms have explicit geometric ratios; there is no
asymptotic or numerical-execution approximation. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section

/-- The positive-scale geometric ratio after one residue period. -/
def fineRatio (α : ℝ) (L : ℕ) : ℝ := (1/2 : ℝ)^((L : ℝ)*α)

/-- The negative-scale geometric ratio after one residue period. -/
def coarseRatio (α : ℝ) (L : ℕ) : ℝ := (1/2 : ℝ)^((L : ℝ)*(1-α))

theorem dyadicScale_neg (j : ℤ) : dyadicScale (-j) = (dyadicScale j)⁻¹ := zpow_neg _ _

theorem dyadicAlpha_add (α : ℝ) (j k : ℤ) :
    dyadicScale (j+k)^α = dyadicScale j^α*dyadicScale k^α := by
  rw [dyadicScale_add,Real.mul_rpow (dyadicScale_pos j).le (dyadicScale_pos k).le]

theorem dyadicAlpha_neg (α : ℝ) (j : ℤ) :
    dyadicScale (-j)^α = dyadicScale j^(-α) := by
  rw [dyadicScale_neg,Real.inv_rpow (dyadicScale_pos j).le,
    Real.rpow_neg (dyadicScale_pos j).le]

theorem dyadicAlpha_nat_mul (α : ℝ) (L n : ℕ) :
    dyadicScale ((L*n : ℕ) : ℤ)^α = fineRatio α L^n := by
  rw [dyadicScale_nat]
  calc
    ((1/2 : ℝ)^(L*n : ℕ))^α = (1/2 : ℝ)^(((L*n : ℕ) : ℝ)*α) :=
      (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1/2) (L*n) α).symm
    _ = (1/2 : ℝ)^(((L : ℝ)*α)*(n : ℝ)) := by
      congr 1
      rw [Nat.cast_mul]
      ring
    _ = fineRatio α L^n := Real.rpow_mul_natCast (by norm_num) ((L : ℝ)*α) n

/-- A fine-side weighted amplitude is exactly a geometric power. -/
theorem fine_weighted_scale (α : ℝ) (j : ℤ) (L n : ℕ) :
    dyadicScale (j+((L*n : ℕ) : ℤ))^(α-1)*dyadicScale (j+((L*n : ℕ) : ℤ)) =
      dyadicScale j^α*fineRatio α L^n := by
  rw [dyadicScale_mul_weight,dyadicAlpha_add,dyadicAlpha_nat_mul]

/-- A coarse-side Lipschitz weight is exactly the other geometric power. -/
theorem coarse_weighted_scale (α : ℝ) (j : ℤ) (L n : ℕ) :
    dyadicScale (j-((L*n : ℕ) : ℤ))^(α-1) =
      dyadicScale j^(α-1)*coarseRatio α L^n := by
  calc
    _ = dyadicScale j^(α-1)*dyadicScale (-((L*n : ℕ) : ℤ))^(α-1) := by
      rw [sub_eq_add_neg,dyadicAlpha_add]
    _ = dyadicScale j^(α-1)*dyadicScale ((L*n : ℕ) : ℤ)^(1-α) := by
      rw [dyadicAlpha_neg]
      congr 2
      ring
    _ = _ := by
      rw [dyadicAlpha_nat_mul]
      rfl

end
end RicciVerification.Snowflake
