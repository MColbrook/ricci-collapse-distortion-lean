module

public import RicciVerification.CompactWeightCalculus
public import RicciVerification.VariableBergerCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Normalize the three actual varying-Berger Ricci coefficients for the
exact compact weights. The geometric Ricci theorem is already proved;
this module identifies its entries with derivatives of the actual compact
meridian warps, before adding the round sphere warp. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Compact
noncomputable section

abbrev baseRicciRadial (m S s : ℝ) : ℝ :=
  -2*m*(deriv (VariableBerger.coefficientH (globalHorizontalWeight S)) s +
    (VariableBerger.coefficientH (globalHorizontalWeight S) s)^2) -
    deriv (VariableBerger.coefficientK (globalVerticalWeight S)) s -
    (VariableBerger.coefficientK (globalVerticalWeight S) s)^2

abbrev baseRicciHorizontal (m S s : ℝ) : ℝ :=
  2*m - 2*VariableBerger.coefficientC (globalHorizontalWeight S) (globalVerticalWeight S) s -
    deriv (VariableBerger.coefficientL (globalHorizontalWeight S)) s -
    ((2*m-2)*VariableBerger.coefficientH (globalHorizontalWeight S) s +
      VariableBerger.coefficientK (globalVerticalWeight S) s) *
        VariableBerger.coefficientL (globalHorizontalWeight S) s

abbrev baseRicciCentral (m S s : ℝ) : ℝ :=
  2*m*(1+VariableBerger.coefficientC (globalHorizontalWeight S) (globalVerticalWeight S) s)^2 -
    deriv (VariableBerger.coefficientM (globalVerticalWeight S)) s -
    (2*m*VariableBerger.coefficientH (globalHorizontalWeight S) s -
      VariableBerger.coefficientK (globalVerticalWeight S) s) *
        VariableBerger.coefficientM (globalVerticalWeight S) s

theorem baseRicciRadial_eq {S : ℝ} (hS : 0 < S) (m s : ℝ) :
    baseRicciRadial m S s = meridianRadialExpression m 0 S s := by
  have ha := globalHorizontalWeight_log_curvature hS s
  have hb := globalVerticalWeight_log_curvature hS s
  unfold baseRicciRadial VariableBerger.coefficientH VariableBerger.coefficientK
    meridianRadialExpression
  linear_combination -(2*m)*ha - hb

theorem baseRicciHorizontal_normalized {S : ℝ} (hS : 0 < S) (m s : ℝ) :
    baseRicciHorizontal m S s / globalHorizontalWeight S s =
      meridianHorizontalExpression m 0 S s := by
  have hAn := (globalHorizontalWeight_pos hS s).ne'
  have hBn := (globalVerticalWeight_pos hS s).ne'
  unfold baseRicciHorizontal VariableBerger.coefficientC VariableBerger.coefficientL
    VariableBerger.coefficientH VariableBerger.coefficientK
  calc
    _ = 2*(m+1)/globalHorizontalWeight S s -
      2*globalVerticalWeight S s/(globalHorizontalWeight S s)^2 -
      deriv (fun t => deriv (globalHorizontalWeight S) t/2) s / globalHorizontalWeight S s -
      ((2*m-2)*(deriv (globalHorizontalWeight S) s/(2*globalHorizontalWeight S s)) +
        deriv (globalVerticalWeight S) s/(2*globalVerticalWeight S s)) *
          (deriv (globalHorizontalWeight S) s/(2*globalHorizontalWeight S s)) := by
        field_simp [hAn, hBn]
        <;> ring
    _ = _ := by
      rw [globalHorizontalWeight_second_normalized hS,
        globalHorizontalWeight_half_log hS, globalVerticalWeight_half_log hS]
      unfold meridianHorizontalExpression globalHorizontalWeight globalVerticalWeight meridianWarp cappedB
      field_simp [(paperA_pos (meridianRadius S s)).ne', (κ_pos hS).ne',
        (add_pos (paperB_pos (meridianRadius S s)) (κ_pos hS)).ne']
      <;> ring

theorem baseRicciCentral_normalized {S : ℝ} (hS : 0 < S) (m s : ℝ) :
    baseRicciCentral m S s / globalVerticalWeight S s = meridianCentralExpression m 0 S s := by
  have hAn := (globalHorizontalWeight_pos hS s).ne'
  have hBn := (globalVerticalWeight_pos hS s).ne'
  unfold baseRicciCentral VariableBerger.coefficientC VariableBerger.coefficientM
    VariableBerger.coefficientH VariableBerger.coefficientK
  calc
    _ = 2*m*globalVerticalWeight S s/(globalHorizontalWeight S s)^2 -
      deriv (fun t => deriv (globalVerticalWeight S) t/2) s / globalVerticalWeight S s -
      (2*m*(deriv (globalHorizontalWeight S) s/(2*globalHorizontalWeight S s)) -
        deriv (globalVerticalWeight S) s/(2*globalVerticalWeight S s)) *
          (deriv (globalVerticalWeight S) s/(2*globalVerticalWeight S s)) := by
        field_simp [hAn, hBn]
        <;> ring
    _ = _ := by
      rw [globalVerticalWeight_second_normalized hS,
        globalHorizontalWeight_half_log hS, globalVerticalWeight_half_log hS]
      unfold meridianCentralExpression globalHorizontalWeight globalVerticalWeight meridianWarp cappedB
      field_simp [(paperA_pos (meridianRadius S s)).ne', (κ_pos hS).ne',
        (add_pos (paperB_pos (meridianRadius S s)) (κ_pos hS)).ne']
      <;> ring

#print axioms baseRicciRadial_eq
#print axioms baseRicciHorizontal_normalized
#print axioms baseRicciCentral_normalized

end
end RicciVerification.Compact
