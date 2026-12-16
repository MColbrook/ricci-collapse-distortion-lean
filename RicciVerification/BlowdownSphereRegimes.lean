module

public import RicciVerification.Warps
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact realizability of the three moving-basepoint sphere-radius regimes
in Proposition6.1. The original paperF is retained. These scalar limits do
not assert pointed convergence or identify any metric-space limit.
Canonical real-power and filter limit proofs are reused from the pinned
Mathlib library (Apache-2.0), with new algebraic assembly here. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RicciVerification.Blowdown
noncomputable section

 def sphericalProfile (r : ℝ) : ℝ := (1+(r⁻¹)^2)^(-(1 : ℝ)/4)

 theorem paperF_sphericalProfile {r : ℝ} (hr : 0<r) :
    paperF r = r^((1 : ℝ)/2)*sphericalProfile r := by
  have hU : paperU r=r^2*(1+(r⁻¹)^2) := by
    unfold paperU
    field_simp [hr.ne']; ring
  have hp : r*r^(-(1 : ℝ)/2)=r^((1 : ℝ)/2) := by
    calc
      _ = r^(1 : ℝ)*r^(-(1 : ℝ)/2) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hr];norm_num
  rw [paperF,hU,Real.mul_rpow (sq_nonneg r) (by positivity)]
  rw [←Real.rpow_natCast r 2,←Real.rpow_mul hr.le]
  rw [show ((2 : ℕ) : ℝ)*(-(1 : ℝ)/4)=-(1 : ℝ)/2 by norm_num]
  rw [←mul_assoc,hp]
  rfl

 theorem sphericalProfile_tendsto_one : Tendsto sphericalProfile atTop (𝓝 1) := by
  change Tendsto (fun r : ℝ => (1+(r⁻¹)^2)^(-(1 : ℝ)/4)) atTop (𝓝 1)
  have h := (tendsto_inv_atTop_zero.pow 2).const_add (1 : ℝ)
  have hr := h.rpow_const (by norm_num : (1+(0 : ℝ)^2)≠0 ∨ 0≤-(1 : ℝ)/4)
  simpa only [sphericalProfile,zero_pow (by decide : (2 : ℕ)≠0),add_zero,Real.one_rpow] using hr

 /-- The actual source spherical warp is asymptotic to sqrt(r). -/
 theorem paperF_div_sqrt_tendsto_one :
    Tendsto (fun r : ℝ => paperF r/Real.sqrt r) atTop (𝓝 1) := by
  apply sphericalProfile_tendsto_one.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [paperF_sphericalProfile hr,Real.sqrt_eq_rpow]
  exact (mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr _).ne').symm

 def radialPower (c a R : ℝ) : ℝ := c*R^a
 def normalizedSphereRadius (c a R : ℝ) : ℝ := paperF (radialPower c a R)/R

 theorem radialPower_tendsto_atTop {c a : ℝ} (hc : 0<c) (ha : 0<a) :
    Tendsto (radialPower c a) atTop atTop :=
    (tendsto_rpow_atTop ha).const_mul_atTop hc

 theorem radialPower_div_eq {c a R : ℝ} (hR : 0<R) :
    radialPower c a R/R=c*R^(a-1) := by
  rw [radialPower,Real.rpow_sub hR,Real.rpow_one]
  ring

 theorem radialPower_escapes {c a : ℝ} (hc : 0<c) (ha : 1<a) :
    Tendsto (fun R : ℝ => radialPower c a R/R) atTop atTop := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr ha)).const_mul_atTop hc
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (radialPower_div_eq hR).symm

 theorem normalizedSphereRadius_eq {c a R : ℝ} (hc : 0<c) (hR : 0<R) :
    normalizedSphereRadius c a R =
      Real.sqrt c*R^(a/2-1)*sphericalProfile (radialPower c a R) := by
  have hr : 0<radialPower c a R := mul_pos hc (Real.rpow_pos_of_pos hR _)
  rw [normalizedSphereRadius,paperF_sphericalProfile hr,radialPower,
    Real.mul_rpow hc.le (Real.rpow_nonneg hR.le _),←Real.rpow_mul hR.le]
  rw [Real.sqrt_eq_rpow,Real.rpow_sub hR,Real.rpow_one]
  rw [show a*((1 : ℝ)/2)=a/2 by ring]
  ring

 /-- Any radius c*R^a with0<a<2 has actual spherical radius tending to0. -/
 theorem normalizedSphereRadius_tendsto_zero {c a : ℝ}
    (hc : 0<c) (ha0 : 0<a) (ha2 : a<2) :
    Tendsto (normalizedSphereRadius c a) atTop (𝓝 0) := by
  have hp : Tendsto (fun R : ℝ => R^(a/2-1)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show (0 : ℝ)<1-a/2 by linarith)
    simpa only [neg_sub,neg_div] using h
  have hprofile := sphericalProfile_tendsto_one.comp (radialPower_tendsto_atTop hc ha0)
  have h := (hp.const_mul (Real.sqrt c)).mul hprofile
  simp only [mul_zero,zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (normalizedSphereRadius_eq hc hR).symm

 /-- Exact middle source choice r=sigma^2 R^2 gives actual radius sigma. -/
 theorem normalizedSphereRadius_tendsto_sigma {σ : ℝ} (hσ : 0<σ) :
    Tendsto (normalizedSphereRadius (σ^2) 2) atTop (𝓝 σ) := by
  have hp := sphericalProfile_tendsto_one.comp
    (radialPower_tendsto_atTop (sq_pos_of_pos hσ) (by norm_num : (0 : ℝ)<2))
  have h := hp.const_mul σ
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [normalizedSphereRadius_eq (sq_pos_of_pos hσ) hR,Real.sqrt_sq hσ.le]
  norm_num

 /-- Every source radius c*R^a with a>2 gives unbounded actual sphere radius. -/
 theorem normalizedSphereRadius_tendsto_atTop {c a : ℝ} (hc : 0<c) (ha : 2<a) :
    Tendsto (normalizedSphereRadius c a) atTop atTop := by
  have hp := (tendsto_rpow_atTop (show (0 : ℝ)<a/2-1 by linarith)).const_mul_atTop
    (Real.sqrt_pos.mpr hc)
  have hprofile := sphericalProfile_tendsto_one.comp
    (radialPower_tendsto_atTop hc (by linarith : 0<a))
  have h := hp.atTop_mul_pos (by norm_num : (0 : ℝ)<1) hprofile
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (normalizedSphereRadius_eq hc hR).symm

 /-- All three explicit source choices escape the pole and realize their
claimed normalized sphere radii. No space convergence follows from this alone. -/
 theorem three_sphere_regimes (σ : ℝ) (hσ : 0<σ) :
    (Tendsto (fun R : ℝ => R^((3 : ℝ)/2)/R) atTop atTop ∧
      Tendsto (fun R : ℝ => paperF (R^((3 : ℝ)/2))/R) atTop (𝓝 0)) ∧
    (Tendsto (fun R : ℝ => (σ^2*R^2)/R) atTop atTop ∧
      Tendsto (fun R : ℝ => paperF (σ^2*R^2)/R) atTop (𝓝 σ)) ∧
    (Tendsto (fun R : ℝ => R^3/R) atTop atTop ∧
      Tendsto (fun R : ℝ => paperF (R^3)/R) atTop atTop) := by
  have h1 := radialPower_escapes (by norm_num : (0 : ℝ)<1) (by norm_num : (1 : ℝ)<3/2)
  have h10 := normalizedSphereRadius_tendsto_zero (by norm_num : (0 : ℝ)<1)
    (by norm_num : (0 : ℝ)<3/2) (by norm_num : (3 : ℝ)/2<2)
  have h2 := radialPower_escapes (sq_pos_of_pos hσ) (by norm_num : (1 : ℝ)<2)
  have h20 := normalizedSphereRadius_tendsto_sigma hσ
  have h3 := radialPower_escapes (by norm_num : (0 : ℝ)<1) (by norm_num : (1 : ℝ)<3)
  have h30 := normalizedSphereRadius_tendsto_atTop (by norm_num : (0 : ℝ)<1) (by norm_num : (2 : ℝ)<3)
  change Tendsto (fun R : ℝ => paperF (1*R^((3 : ℝ)/2))/R) atTop (𝓝 0) at h10
  change Tendsto (fun R : ℝ => paperF (σ^2*R^(2 : ℝ))/R) atTop (𝓝 σ) at h20
  change Tendsto (fun R : ℝ => paperF (1*R^(3 : ℝ))/R) atTop atTop at h30
  simpa only [radialPower,one_mul,Real.rpow_natCast,Real.rpow_ofNat] using
    And.intro (And.intro h1 h10) (And.intro (And.intro h2 h20) (And.intro h3 h30))

#print axioms paperF_sphericalProfile
#print axioms sphericalProfile_tendsto_one
#print axioms paperF_div_sqrt_tendsto_one
#print axioms radialPower_escapes
#print axioms normalizedSphereRadius_eq
#print axioms normalizedSphereRadius_tendsto_zero
#print axioms normalizedSphereRadius_tendsto_sigma
#print axioms normalizedSphereRadius_tendsto_atTop
#print axioms three_sphere_regimes
end
end RicciVerification.Blowdown