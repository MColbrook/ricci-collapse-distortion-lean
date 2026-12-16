module

public import RicciVerification.SnowflakeDyadic
import Lean.Elab.Tactic.Omega

/-! Actual integer residue representatives and comparable dyadic scales
for all the finitely many coordinates of the Assouad map. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace RicciVerification.Snowflake
noncomputable section

theorem dyadicScale_antitone : Antitone dyadicScale := by
  intro j k hjk
  unfold dyadicScale
  rw [← Real.rpow_intCast,← Real.rpow_intCast]
  apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  exact_mod_cast hjk

theorem dyadicScale_sub_nat (j : ℤ) (L : ℕ) :
    dyadicScale (j-(L : ℤ)) = dyadicScale j*(2 : ℝ)^L := by
  rw [sub_eq_add_neg,dyadicScale_add,dyadicScale_neg_nat]

theorem exists_residue_representative {L : ℕ} (hL : 1 ≤ L) (j : ℤ) (l : Fin L) :
    ∃ k : ℤ, (l.val : ℤ)+(L : ℤ)*k ≤ j ∧ j < (l.val : ℤ)+(L : ℤ)*k+(L : ℤ) := by
  have hL0 : 0 < (L : ℤ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have h0 := Int.emod_nonneg (j-(l.val : ℤ)) (ne_of_gt hL0)
  have h1 := Int.emod_lt_of_pos (j-(l.val : ℤ)) hL0
  have h2 := Int.emod_add_mul_ediv (j-(l.val : ℤ)) (L : ℤ)
  refine ⟨(j-(l.val : ℤ))/(L : ℤ),?_,?_⟩
  · nlinarith only [h0,h1,h2]
  · nlinarith only [h0,h1,h2]

/-- Every residue class contains a scale not smaller than d/8 and no
larger than 2^L times d, uniformly in the distance and metric space. -/
theorem exists_residue_scale {L : ℕ} (hL : 1 ≤ L) {d : ℝ} (hd : 0 < d) (l : Fin L) :
    ∃ k : ℤ, d/8 ≤ dyadicScale ((l.val : ℤ)+(L : ℤ)*k) ∧
      dyadicScale ((l.val : ℤ)+(L : ℤ)*k) ≤ (2 : ℝ)^L*d := by
  obtain ⟨j,hlo,hhi⟩ := exists_appropriate_dyadic_scale hd
  obtain ⟨k,hkj,hjk⟩ := exists_residue_representative hL j l
  have hlow := dyadicScale_antitone hkj
  have hjk' : j-(L : ℤ) ≤ (l.val : ℤ)+(L : ℤ)*k := by omega
  have hu := dyadicScale_antitone hjk'
  rw [dyadicScale_sub_nat] at hu
  refine ⟨k,by linarith,?_⟩
  calc
    _ ≤ dyadicScale j*(2 : ℝ)^L := hu
    _ ≤ d*(2 : ℝ)^L := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) L)
    _ = _ := mul_comm _ _

end
end RicciVerification.Snowflake
