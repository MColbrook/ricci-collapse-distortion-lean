module

public import RicciVerification.Warps
public import TauCeti.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact fixed-basepoint blowdown coefficients from source (6.1).
The limits below retain the original logarithmic and central weights,
and are uniform on every compact subset of positive radii. They are
coefficient limits only: metric completion and pointed distance comparison
are separate geometric obligations. Canonical real-power/logarithm and
compact joint-continuity theorems are reused from Mathlib/Tau Ceti,
Apache-2.0; see the pinned dependency manifest for their exact versions. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Blowdown
noncomputable section

 def horizontalRatio (R u : ℝ) : ℝ := paperA (R*u)/paperA R
 def centralRatio (R u : ℝ) : ℝ := paperB (R*u)/paperB R
 def coupling (R : ℝ) : ℝ := R*paperB R/(paperA R)^2
 def parameters (R : ℝ) : ℝ × ℝ := (R⁻¹,(paperL R)⁻¹)
 def unitRatio (z : (ℝ × ℝ) × ℝ) : ℝ :=
    (z.1.1^2+z.2^2)/(z.1.1^2+1)
 def logRatio (z : (ℝ × ℝ) × ℝ) : ℝ := 1+z.1.2*Real.log (unitRatio z)
 def horizontalModel (z : (ℝ × ℝ) × ℝ) : ℝ := logRatio z^(-(1:ℝ)/8)
 def centralModel (z : (ℝ × ℝ) × ℝ) : ℝ :=
    unitRatio z^(-(1:ℝ)/2)*logRatio z^(-(3:ℝ)/4)

 theorem paperL_tendsto_atTop : Tendsto paperL atTop atTop := by
  have hU : Tendsto paperU atTop atTop := by
    unfold paperU
    exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  unfold paperL
  exact tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp hU)

 theorem parameters_tendsto : Tendsto parameters atTop (𝓝 (0,0)) :=
    tendsto_inv_atTop_zero.prodMk_nhds (tendsto_inv_atTop_zero.comp paperL_tendsto_atTop)

 theorem unitRatio_eq {R : ℝ} (hR : R ≠ 0) (u : ℝ) :
    unitRatio (parameters R,u)=paperU (R*u)/paperU R := by
  have hU := (paperU_pos R).ne'
  unfold unitRatio parameters paperU at *
  field_simp
  <;> ring

 theorem logRatio_eq {R : ℝ} (hR : R ≠ 0) (u : ℝ) :
    logRatio (parameters R,u)=paperL (R*u)/paperL R := by
  have hL := (paperL_pos R).ne'
  rw [logRatio,unitRatio_eq hR,Real.log_div (paperU_pos (R*u)).ne' (paperU_pos R).ne']
  unfold parameters paperL at *
  field_simp
  <;> ring

 theorem horizontalModel_eq {R : ℝ} (hR : R ≠ 0) (u : ℝ) :
    horizontalModel (parameters R,u)=horizontalRatio R u := by
  rw [horizontalModel,logRatio_eq hR,Real.div_rpow (paperL_pos (R*u)).le (paperL_pos R).le]
  rfl

 theorem centralModel_eq {R : ℝ} (hR : R ≠ 0) (u : ℝ) :
    centralModel (parameters R,u)=centralRatio R u := by
  rw [centralModel,unitRatio_eq hR,logRatio_eq hR,
    Real.div_rpow (paperU_pos (R*u)).le (paperU_pos R).le,
    Real.div_rpow (paperL_pos (R*u)).le (paperL_pos R).le]
  unfold centralRatio paperB
  field_simp
  <;> ring

 theorem unitRatio_continuousAt_zero {u : ℝ} (hu : 0 < u) :
    ContinuousAt unitRatio ((0,0),u) := by
  unfold unitRatio
  exact ((continuousAt_fst.fst.pow 2).add (continuousAt_snd.pow 2)).div
    ((continuousAt_fst.fst.pow 2).add continuousAt_const) (by norm_num)

 theorem logRatio_continuousAt_zero {u : ℝ} (hu : 0 < u) :
    ContinuousAt logRatio ((0,0),u) := by
  have hU := unitRatio_continuousAt_zero hu
  have hU0 : unitRatio ((0,0),u) ≠ 0 := by
    simpa [unitRatio] using (sq_pos_of_pos hu).ne'
  exact continuousAt_const.add (continuousAt_fst.snd.mul (hU.log hU0))

 theorem horizontalModel_continuousAt_zero {u : ℝ} (hu : 0 < u) :
    ContinuousAt horizontalModel ((0,0),u) := by
  exact (logRatio_continuousAt_zero hu).rpow_const (by simp [logRatio])

 theorem centralModel_continuousAt_zero {u : ℝ} (hu : 0 < u) :
    ContinuousAt centralModel ((0,0),u) := by
  have hU0 : unitRatio ((0,0),u) ≠ 0 := by
    simpa [unitRatio] using (sq_pos_of_pos hu).ne'
  exact ((unitRatio_continuousAt_zero hu).rpow_const (Or.inl hU0)).mul
    ((logRatio_continuousAt_zero hu).rpow_const (by simp [logRatio]))

 theorem horizontalModel_zero (u : ℝ) : horizontalModel ((0,0),u)=1 := by
  simp [horizontalModel,logRatio]

 theorem centralModel_zero {u : ℝ} (hu : 0 < u) : centralModel ((0,0),u)=u⁻¹ := by
  simp only [centralModel,unitRatio,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,zero_add,
    div_one,logRatio,zero_mul,add_zero,Real.one_rpow,mul_one]
  rw [←Real.rpow_natCast u 2,←Real.rpow_mul hu.le]
  norm_num [Real.rpow_neg_one]

 /-- Exact A_R tends to one uniformly away from the singular boundary. -/
 theorem horizontalRatio_tendstoUniformlyOn {K : Set ℝ} (hK : IsCompact K)
    (hKpos : K ⊆ Set.Ioi (0:ℝ)) :
    TendstoUniformlyOn horizontalRatio (fun _ => 1) atTop K := by
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun t u => horizontalModel (t,u))
    (q := ((0:ℝ),0)) (fun u hu => horizontalModel_continuousAt_zero (hKpos hu))
  have hs : TendstoUniformlyOn (fun R u => horizontalModel (parameters R,u))
      (fun u => horizontalModel ((0,0),u)) atTop K := fun v hv => parameters_tendsto (h v hv)
  have he : ∀ᶠ R : ℝ in atTop, ∀ u ∈ K,
      horizontalModel (parameters R,u)=horizontalRatio R u := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR u _
    exact horizontalModel_eq hR.ne' u
  have hz : (fun u => horizontalModel ((0,0),u))=(fun _ : ℝ => 1) :=
    funext horizontalModel_zero
  rw [hz] at hs
  exact hs.congr he

 /-- Exact B_R tends to u inverse uniformly on every compact positive set. -/
 theorem centralRatio_tendstoUniformlyOn {K : Set ℝ} (hK : IsCompact K)
    (hKpos : K ⊆ Set.Ioi (0:ℝ)) :
    TendstoUniformlyOn centralRatio (fun u => u⁻¹) atTop K := by
  have h := hK.tendstoUniformlyOn_of_continuousAt
    (Φ := fun t u => centralModel (t,u))
    (q := ((0:ℝ),0)) (fun u hu => centralModel_continuousAt_zero (hKpos hu))
  have hs : TendstoUniformlyOn (fun R u => centralModel (parameters R,u))
      (fun u => centralModel ((0,0),u)) atTop K := fun v hv => parameters_tendsto (h v hv)
  have he : ∀ᶠ R : ℝ in atTop, ∀ u ∈ K,
      centralModel (parameters R,u)=centralRatio R u := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR u _
    exact centralModel_eq hR.ne' u
  have hh := hs.congr he
  exact hh.congr_right (fun u hu => centralModel_zero (hKpos hu))

#print axioms horizontalRatio_tendstoUniformlyOn
#print axioms centralRatio_tendstoUniformlyOn
#print axioms parameters_tendsto

end
end RicciVerification.Blowdown
