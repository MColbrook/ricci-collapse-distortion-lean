module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact kernel-checked scalar charges for the real low-density
removal/filling cases. Constants are explicit integer expressions.
No native arithmetic, asymptotic approximation or unproved geometric
conclusion is assumed; actual geometric inputs are discharged separately. -/
@[expose] public section
set_option maxHeartbeats 1500000
namespace RicciVerification.L1Perimeter

abbrev lowDensityThreshold : ℕ := 4*32768*16*2000^6+1000000

lemma lowDensityThreshold_ge_million : 1000000 ≤ lowDensityThreshold := by
  norm_num [lowDensityThreshold]

/-- Actual coarea/volume inputs imply the precise scaled crossing bound;
positive radius cancellation is kernel checked rather than approximated. -/
theorem coarea_small_volume_scaled {B N R V : ℕ} {C : ℝ} (hN : 1 ≤ N)
    (hRN : R ≤ 2000*N) (hCoarea : (N : ℝ)*C ≤ 16*(V : ℝ))
    (hSmall : B^6*V<R^6) :
    (B : ℝ)^6*C ≤ (16*2000^6 : ℝ)*(N : ℝ)^5 := by
  have hNp : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hSmallR : (B : ℝ)^6*(V : ℝ)<(R : ℝ)^6 := by exact_mod_cast hSmall
  have hRNReal : (R : ℝ) ≤ 2000*(N : ℝ) := by exact_mod_cast hRN
  have hR6 : (R : ℝ)^6 ≤ (2000*(N : ℝ))^6 := by gcongr
  have hScaled : (B : ℝ)^6*((N : ℝ)*C) ≤ 16*(R : ℝ)^6 := by
    calc
      _ ≤ (B : ℝ)^6*(16*(V : ℝ)) := mul_le_mul_of_nonneg_left hCoarea (by positivity)
      _ = 16*((B : ℝ)^6*(V : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSmallR.le (by norm_num)
  apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hNp
  calc
    (N : ℝ)*((B : ℝ)^6*C)=(B : ℝ)^6*((N : ℝ)*C) := by ring
    _ ≤ 16*(R : ℝ)^6 := hScaled
    _ ≤ 16*(2000*(N : ℝ))^6 := mul_le_mul_of_nonneg_left hR6 (by norm_num)
    _ = _ := by ring

/-- One fixed explicit large parameter makes the actual old captured
energy at least four times the actual crossing charge. -/
theorem low_density_cross_control {B N : ℕ} {E C : ℝ} (hB : lowDensityThreshold ≤ B)
    (hC : 0 ≤ C) (hLower : (N : ℝ)^5 ≤ 32768*(B : ℝ)^5*E)
    (hCross : (B : ℝ)^6*C ≤ (16*2000^6 : ℝ)*(N : ℝ)^5) : 4*C ≤ E := by
  have hBM : 1000000 ≤ B := lowDensityThreshold_ge_million.trans hB
  have hBp : (0 : ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have hB5 : 0<(B : ℝ)^5 := pow_pos hBp _
  have hLargeNat : 4*32768*16*2000^6 ≤ B := by unfold lowDensityThreshold at hB;omega
  have hLarge : (4*(32768*(16*2000^6)) : ℝ) ≤ B := by exact_mod_cast hLargeNat
  have hProduct : (B : ℝ)^5*((B : ℝ)*C) ≤
      (B : ℝ)^5*((32768*(16*2000^6) : ℝ)*E) := by
    calc
      _ = (B : ℝ)^6*C := by ring
      _ ≤ (16*2000^6 : ℝ)*(N : ℝ)^5 := hCross
      _ ≤ (16*2000^6 : ℝ)*(32768*(B : ℝ)^5*E) :=
        mul_le_mul_of_nonneg_left hLower (by norm_num)
      _ = _ := by ring
  have hBC : (B : ℝ)*C ≤ (32768*(16*2000^6) : ℝ)*E := le_of_mul_le_mul_left hProduct hB5
  have hComp : (32768*(16*2000^6) : ℝ)*(4*C) ≤ (32768*(16*2000^6) : ℝ)*E := by
    calc
      _ = (4*(32768*(16*2000^6)) : ℝ)*C := by ring
      _ ≤ (B : ℝ)*C := mul_le_mul_of_nonneg_right hLarge hC
      _ ≤ _ := hBC
  exact le_of_mul_le_mul_left hComp (by norm_num)

/-- A TRUE integer perimeter decrease and the scaled R^5 charge follow
from the actual captured-energy and crossing estimates. -/
theorem low_density_perimeter_charge {B N P Q : ℕ} {E C : ℝ}
    (hB : lowDensityThreshold ≤ B) (hE : 1 ≤ E) (hC : 0 ≤ C)
    (hLower : (N : ℝ)^5 ≤ 32768*(B : ℝ)^5*E)
    (hCross : (B : ℝ)^6*C ≤ (16*2000^6 : ℝ)*(N : ℝ)^5)
    (hPer : (Q : ℝ)+E ≤ (P : ℝ)+2*C) :
    Q<P ∧ N^5 ≤ 65536*B^5*(P-Q) := by
  have hFour := low_density_cross_control hB hC hLower hCross
  have hDiff : E ≤ 2*((P : ℝ)-(Q : ℝ)) := by linarith
  have hQP : (Q : ℝ)<P := by linarith
  have hQPNat : Q<P := by exact_mod_cast hQP
  refine ⟨hQPNat,?_⟩
  have hCastDiff : ((P-Q : ℕ) : ℝ)=(P : ℝ)-(Q : ℝ) := Nat.cast_sub hQPNat.le
  have hCharge : (N : ℝ)^5 ≤ 65536*(B : ℝ)^5*((P-Q : ℕ) : ℝ) := by
    calc
      _ ≤ 32768*(B : ℝ)^5*E := hLower
      _ ≤ 32768*(B : ℝ)^5*(2*((P : ℝ)-(Q : ℝ))) :=
        mul_le_mul_of_nonneg_left hDiff (by positivity)
      _ = _ := by rw [hCastDiff];ring
  exact_mod_cast hCharge

#print axioms coarea_small_volume_scaled
#print axioms low_density_cross_control
#print axioms low_density_perimeter_charge

end RicciVerification.L1Perimeter
