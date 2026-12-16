module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Arithmetic scale choice for common-ambient finite coarse models.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coarse scales, localization and common-ambient
planning and is excluded from independent complete-body reviews of this
implementation. The author ran no Lean, SSH, native checks, logs or Comparator.

Natural division/remainder and cast arithmetic retain the original Lean
and Mathlib contributors' Apache2 attribution, including Mario Carneiro,
Yael Dillies, Patrick Stevens and the original contributors. The pinned
inverse-natural limits retain Sebastien Gouezel's, Johannes Holzl's,
Yury Kudryashov's, Patrick Massot's and the original contributors' attribution.
Ordered powers, field algebra and the squeeze theorem retain their pinned
Mathlib attribution.

The chosen natural scale is k(r)=r/M. For natural M>=1 and r>=M it lies
between one and r, r<=2*M*k, and its real ratio lies between 1/(2M) and 1/M.
The exact remainder identity bounds the ratio error by 1/r and yields
k(r)/r -> 1/M. The explicit label coefficient 2*C*M is fixed before r.
The H5 boundary quotient k^5/r^6 is at most 1/r when k<=r and r>=1;
every fixed finite-cardinality multiple therefore tends to zero.
The boundary-limit lemma also holds for M=0 by total natural division,
but positive-scale geometric applications use M>=1.

No label set, cut, measure, source regularity, compactness, classification
or Naor--Young endpoint is assumed or asserted in this arithmetic module. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Filter
open scoped Topology

namespace RicciVerification.L1CoarseScaleChoice
noncomputable section

def coarseScale (M r : ℕ) : ℕ := r/M

/-- This coefficient depends only on C and M, before r or any cut is selected. -/
def fixedLabelCoefficient (C M : ℕ) : ℕ := 2*C*M

theorem coarseScale_mul_le (M r : ℕ) :
    M*coarseScale M r≤r := by
  simpa only [coarseScale,Nat.mul_comm] using Nat.div_mul_le_self r M

theorem coarseScale_bounds {M r : ℕ} (hM : 1≤M) (hMr : M≤r) :
    1≤coarseScale M r ∧ coarseScale M r≤r := by
  have hp : 0<r/M := Nat.div_pos hMr (by omega)
  exact ⟨hp,Nat.div_le_self r M⟩

theorem radius_le_double_M_scale {M r : ℕ} (hM : 1≤M) (hMr : M≤r) :
    r≤2*M*coarseScale M r := by
  have hk := (coarseScale_bounds hM hMr).1
  have hrem : r%M<M := Nat.mod_lt r (by omega)
  have he : r%M+M*coarseScale M r=r := by
    simpa only [coarseScale] using Nat.mod_add_div r M
  have hMk : M≤M*coarseScale M r := by
    simpa only [mul_one] using Nat.mul_le_mul_left M hk
  nlinarith only [he,hrem,hMk]

theorem coarseScale_ratio_upper {M r : ℕ} (hM : 1≤M) (hMr : M≤r) :
    (coarseScale M r : ℝ)/(r : ℝ)≤1/(M : ℝ) := by
  have hMR : (0 : ℝ)<(M : ℝ) := by exact_mod_cast (show 0<M by omega)
  have hrR : (0 : ℝ)<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hprod : (M : ℝ)*(coarseScale M r : ℝ)≤(r : ℝ) := by
    exact_mod_cast coarseScale_mul_le M r
  apply (div_le_div_iff₀ hrR hMR).mpr
  nlinarith only [hprod]

theorem coarseScale_ratio_lower {M r : ℕ} (hM : 1≤M) (hMr : M≤r) :
    1/(2*(M : ℝ))≤(coarseScale M r : ℝ)/(r : ℝ) := by
  have hMR : (0 : ℝ)<(M : ℝ) := by exact_mod_cast (show 0<M by omega)
  have hrR : (0 : ℝ)<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hprod : (r : ℝ)≤2*(M : ℝ)*(coarseScale M r : ℝ) := by
    exact_mod_cast radius_le_double_M_scale hM hMr
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hMR) hrR).mpr
  nlinarith only [hprod]

theorem coarseScale_ratio_error_eq_mod {M r : ℕ} (hM : 1≤M) (hMr : M≤r) :
    1/(M : ℝ)-(coarseScale M r : ℝ)/(r : ℝ)=
      (r%M : ℝ)/((M : ℝ)*(r : ℝ)) := by
  have hMR : (0 : ℝ)<(M : ℝ) := by exact_mod_cast (show 0<M by omega)
  have hrR : (0 : ℝ)<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have heN : r%M+M*coarseScale M r=r := by
    simpa only [coarseScale] using Nat.mod_add_div r M
  have he : (r%M : ℝ)+(M : ℝ)*(coarseScale M r : ℝ)=(r : ℝ) := by
    exact_mod_cast heN
  field_simp [hMR.ne',hrR.ne'] <;> nlinarith only [he]

theorem coarseScale_ratio_error_bounds {M r : ℕ} (hM : 1≤M) (hMr : M≤r) :
    0≤1/(M : ℝ)-(coarseScale M r : ℝ)/(r : ℝ) ∧
      1/(M : ℝ)-(coarseScale M r : ℝ)/(r : ℝ)≤1/(r : ℝ) := by
  have hMR : (0 : ℝ)<(M : ℝ) := by exact_mod_cast (show 0<M by omega)
  have hrR : (0 : ℝ)<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hrem : (r%M : ℝ)≤(M : ℝ) := by
    exact_mod_cast (Nat.mod_lt r (show 0<M by omega)).le
  rw [coarseScale_ratio_error_eq_mod hM hMr]
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hMR.le hrR.le)
  · apply (div_le_div_iff₀ (mul_pos hMR hrR) hrR).mpr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hrem hrR.le

theorem scaled_radius_le_fixed_label {M r : ℕ} (hM : 1≤M) (hMr : M≤r) (C : ℕ) :
    C*r≤fixedLabelCoefficient C M*coarseScale M r := by
  calc
    C*r≤C*(2*M*coarseScale M r) :=
      Nat.mul_le_mul_left C (radius_le_double_M_scale hM hMr)
    _=fixedLabelCoefficient C M*coarseScale M r := by
      unfold fixedLabelCoefficient
      ring

theorem coarseScale_ratio_error_tendsto_zero {M : ℕ} (hM : 1≤M) :
    Tendsto
      (fun r : ℕ => 1/(M : ℝ)-(coarseScale M r : ℝ)/(r : ℝ))
      atTop (𝓝 0) := by
  have hMr : ∀ᶠ r : ℕ in atTop,M≤r := eventually_ge_atTop M
  exact squeeze_zero'
    (hMr.mono (fun r hr => (coarseScale_ratio_error_bounds hM hr).1))
    (hMr.mono (fun r hr => (coarseScale_ratio_error_bounds hM hr).2))
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))

theorem coarseScale_ratio_tendsto {M : ℕ} (hM : 1≤M) :
    Tendsto (fun r : ℕ => (coarseScale M r : ℝ)/(r : ℝ))
      atTop (𝓝 (1/(M : ℝ))) := by
  have hc :
      Tendsto (fun _r : ℕ => 1/(M : ℝ)) atTop (𝓝 (1/(M : ℝ))) :=
    tendsto_const_nhds
  have h := hc.sub (coarseScale_ratio_error_tendsto_zero hM)
  have he :
      (fun r : ℕ =>
        1/(M : ℝ)-(1/(M : ℝ)-(coarseScale M r : ℝ)/(r : ℝ)))=
      (fun r : ℕ => (coarseScale M r : ℝ)/(r : ℝ)) := by
    funext r
    ring
  rw [he,sub_zero] at h
  exact h

theorem h5_boundary_quotient_bounds {k r : ℕ} (hr : 1≤r) (hkr : k≤r) :
    0≤(k : ℝ)^5/(r : ℝ)^6 ∧
      (k : ℝ)^5/(r : ℝ)^6≤1/(r : ℝ) := by
  have hrR : (0 : ℝ)<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  have hkrR : (k : ℝ)≤(r : ℝ) := by exact_mod_cast hkr
  have hp : (k : ℝ)^5≤(r : ℝ)^5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hkrR 5
  constructor
  · exact div_nonneg (pow_nonneg (Nat.cast_nonneg k) 5) (pow_nonneg hrR.le 6)
  · calc
      (k : ℝ)^5/(r : ℝ)^6≤(r : ℝ)^5/(r : ℝ)^6 :=
        div_le_div_of_nonneg_right hp (pow_nonneg hrR.le 6)
      _=1/(r : ℝ) := by field_simp [hrR.ne'] <;> ring

/-- Fixed cardinality N and fixed M are chosen before the escaping natural r. -/
theorem h5_chosen_boundary_tendsto_zero (M N : ℕ) :
    Tendsto
      (fun r : ℕ => (N : ℝ)*4*(coarseScale M r : ℝ)^5/(r : ℝ)^6)
      atTop (𝓝 0) := by
  have hlo :
      ∀ᶠ r : ℕ in atTop,0≤(N : ℝ)*4*(coarseScale M r : ℝ)^5/(r : ℝ)^6 :=
    Filter.Eventually.of_forall (fun r => div_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (by norm_num))
        (pow_nonneg (Nat.cast_nonneg _) 5))
      (pow_nonneg (Nat.cast_nonneg r) 6))
  have hup :
      ∀ᶠ r : ℕ in atTop,
        (N : ℝ)*4*(coarseScale M r : ℝ)^5/(r : ℝ)^6≤(N : ℝ)*4/(r : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have hk : coarseScale M r≤r := Nat.div_le_self r M
    have h := (h5_boundary_quotient_bounds hr hk).2
    calc
      _=((N : ℝ)*4)*((coarseScale M r : ℝ)^5/(r : ℝ)^6) := by ring
      _≤((N : ℝ)*4)*(1/(r : ℝ)) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg N) (by norm_num))
      _=(N : ℝ)*4/(r : ℝ) := by ring
  exact squeeze_zero' hlo hup
    (tendsto_const_div_atTop_nhds_zero_nat ((N : ℝ)*4))

theorem h5_finite_family_boundary_tendsto_zero {α : Type*}
    (M : ℕ) (Q : Finset α) :
    Tendsto
      (fun r : ℕ => (Q.card : ℝ)*4*(coarseScale M r : ℝ)^5/(r : ℝ)^6)
      atTop (𝓝 0) :=
  h5_chosen_boundary_tendsto_zero M Q.card

end
end RicciVerification.L1CoarseScaleChoice

#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale
#print axioms RicciVerification.L1CoarseScaleChoice.fixedLabelCoefficient
#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale_mul_le
#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale_bounds
#print axioms RicciVerification.L1CoarseScaleChoice.radius_le_double_M_scale
#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale_ratio_upper
#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale_ratio_lower
#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale_ratio_error_eq_mod
#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale_ratio_error_bounds
#print axioms RicciVerification.L1CoarseScaleChoice.scaled_radius_le_fixed_label
#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale_ratio_error_tendsto_zero
#print axioms RicciVerification.L1CoarseScaleChoice.coarseScale_ratio_tendsto
#print axioms RicciVerification.L1CoarseScaleChoice.h5_boundary_quotient_bounds
#print axioms RicciVerification.L1CoarseScaleChoice.h5_chosen_boundary_tendsto_zero
#print axioms RicciVerification.L1CoarseScaleChoice.h5_finite_family_boundary_tendsto_zero