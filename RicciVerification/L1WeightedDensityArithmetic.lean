module

public import RicciVerification.L1SmallBoundaryVolume
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact paid perimeter charges with the absolute small-volume factor
actually obtained from the proved strong relative isoperimetric estimate.
The geometric quantities are discharged by the low-boundary supplier;
no decrease, regularity or NY conclusion is assumed here. -/
@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace RicciVerification.L1Perimeter

/-- True coarea and the actual weak small-volume bound retain the fixed
absolute volume factor under the exact radius cancellation. -/
theorem coarea_weighted_volume_scaled {B N R V : ℕ} (hN : 1 ≤ N)
    {C : ℝ} (hRN : R ≤ 2000*N) (hCoarea : (N : ℝ)*C ≤ 16*(V : ℝ))
    (hSmall : B^6*V ≤ boundaryVolumeFactor*R^6) :
    (B : ℝ)^6*C ≤ (16*2000^6 : ℝ)*(boundaryVolumeFactor : ℝ)*(N : ℝ)^5 := by
  have hNp : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hSmallR : (B : ℝ)^6*(V : ℝ) ≤ (boundaryVolumeFactor : ℝ)*(R : ℝ)^6 := by exact_mod_cast hSmall
  have hRNReal : (R : ℝ) ≤ 2000*(N : ℝ) := by exact_mod_cast hRN
  have hR6 : (R : ℝ)^6 ≤ (2000*(N : ℝ))^6 := by gcongr
  have hScaled : (B : ℝ)^6*((N : ℝ)*C) ≤ 16*(boundaryVolumeFactor : ℝ)*(R : ℝ)^6 := by
    calc
      _ ≤ (B : ℝ)^6*(16*(V : ℝ)) := mul_le_mul_of_nonneg_left hCoarea (by positivity)
      _ = 16*((B : ℝ)^6*(V : ℝ)) := by ring
      _ ≤ _ := by nlinarith only [hSmallR]
  apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hNp
  calc
    (N : ℝ)*((B : ℝ)^6*C)=(B : ℝ)^6*((N : ℝ)*C) := by ring
    _ ≤ 16*(boundaryVolumeFactor : ℝ)*(R : ℝ)^6 := hScaled
    _ ≤ 16*(boundaryVolumeFactor : ℝ)*(2000*(N : ℝ))^6 :=
      mul_le_mul_of_nonneg_left hR6 (by positivity)
    _ = _ := by ring

/-- The actual fixed threshold absorbs the isoperimetric factor and
makes the captured old energy at least four times the crossing charge. -/
theorem weighted_density_cross_control {B N : ℕ} {E C : ℝ}
    (hB : boundaryDensityThreshold ≤ B) (hC : 0 ≤ C)
    (hLower : (N : ℝ)^5 ≤ 32768*(B : ℝ)^5*E)
    (hCross : (B : ℝ)^6*C ≤
      (16*2000^6 : ℝ)*(boundaryVolumeFactor : ℝ)*(N : ℝ)^5) : 4*C ≤ E := by
  have hBM : 1000000 ≤ B := lowDensityThreshold_ge_million.trans
    (boundaryDensityThreshold_ge_low.trans hB)
  have hBp : (0 : ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have hB5 : 0<(B : ℝ)^5 := pow_pos hBp _
  have hLargeNat : 4*32768*16*2000^6*boundaryVolumeFactor ≤ B := by
    calc
      _ ≤ 4*32768*16*2000^6*boundaryVolumeFactor+1000000 := Nat.le_add_right _ _
      _ ≤ 4*32768*16*2000^6*boundaryVolumeFactor+1000000+lowDensityThreshold := Nat.le_add_right _ _
      _ ≤ B := hB
  have hLarge : (4*(32768*(16*2000^6)*(boundaryVolumeFactor : ℝ)) : ℝ) ≤ B := by exact_mod_cast hLargeNat
  have hDpos : (0 : ℝ)<boundaryVolumeFactor := by exact_mod_cast boundaryVolumeFactor_pos
  have hProduct : (B : ℝ)^5*((B : ℝ)*C) ≤
      (B : ℝ)^5*((32768*(16*2000^6)*(boundaryVolumeFactor : ℝ) : ℝ)*E) := by
    calc
      _ = (B : ℝ)^6*C := by ring
      _ ≤ (16*2000^6 : ℝ)*(boundaryVolumeFactor : ℝ)*(N : ℝ)^5 := hCross
      _ ≤ (16*2000^6 : ℝ)*(boundaryVolumeFactor : ℝ)*(32768*(B : ℝ)^5*E) :=
        mul_le_mul_of_nonneg_left hLower (by positivity)
      _ = _ := by ring
  have hBC : (B : ℝ)*C ≤ (32768*(16*2000^6)*(boundaryVolumeFactor : ℝ) : ℝ)*E :=
    le_of_mul_le_mul_left hProduct hB5
  have hComp : (32768*(16*2000^6)*(boundaryVolumeFactor : ℝ) : ℝ)*(4*C) ≤
      (32768*(16*2000^6)*(boundaryVolumeFactor : ℝ) : ℝ)*E := by
    calc
      _ = (4*(32768*(16*2000^6)*(boundaryVolumeFactor : ℝ)) : ℝ)*C := by ring
      _ ≤ (B : ℝ)*C := mul_le_mul_of_nonneg_right hLarge hC
      _ ≤ _ := hBC
  exact le_of_mul_le_mul_left hComp (by positivity)

/-- Genuine strict integer perimeter decrease and the same fifth-power
paid charge now follow for the actual low-boundary volume alternative. -/
theorem weighted_density_perimeter_charge {B N P Q : ℕ} {E C : ℝ}
    (hB : boundaryDensityThreshold ≤ B) (hE : 1 ≤ E) (hC : 0 ≤ C)
    (hLower : (N : ℝ)^5 ≤ 32768*(B : ℝ)^5*E)
    (hCross : (B : ℝ)^6*C ≤
      (16*2000^6 : ℝ)*(boundaryVolumeFactor : ℝ)*(N : ℝ)^5)
    (hPer : (Q : ℝ)+E ≤ (P : ℝ)+2*C) :
    Q<P ∧ N^5 ≤ 65536*B^5*(P-Q) := by
  have hFour := weighted_density_cross_control hB hC hLower hCross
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

#print axioms coarea_weighted_volume_scaled
#print axioms weighted_density_cross_control
#print axioms weighted_density_perimeter_charge

end RicciVerification.L1Perimeter
