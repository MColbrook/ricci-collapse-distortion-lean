module

public import RicciVerification.L1CharacteristicTube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Derived characteristic-tube membership of ACTUAL crossing starts.

Author: primary Codex AI. This reuses the separately credited actual affine
crossing localization, characteristic signs, and regular-boundary packing.
Canonical ordered-field, finite-sum and proof-producing algebra interfaces
retain the pinned Lean/Mathlib Apache 2.0 attribution.

A common affine model with error small at scale r gives actual boundary
residual control. If all four horizontal coordinates are within s of its
characteristic center and 4*(r+1)<=s, the residual is at most |gamma| *s^2.
Thus residual membership in the characteristic tube is DERIVED, rather than
assumed. Its separated actual boundary starts obey the proved fifth-power
packing bound. The same finite error set is used for all crossings; its
radius-(r+1) geometric containments do not require r+1<=N. This is a local
concentration lemma, not a proof that most approximating planes are tilted
or vertical, nor an asserted stopping-time or NY theorem. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1CharacteristicBoundaryConcentration
noncomputable section
open Lattice L1Perimeter L1OrientedPlaneStability L1CharacteristicTube
open L1AffineBoundaryLocalization
attribute [local instance] Classical.propDecidable

theorem effective_coefficient_bounds (alpha beta : Fin 2 → ℝ) (gamma s : ℝ)
    (hg : gamma≠0) (b : Point 2)
    (hnear : ∀j, |(b.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j| ≤ s ∧
      |(b.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j| ≤ s) (j : Fin 2) :
    |alpha j-gamma*(b.y j : ℝ)/2| ≤ |gamma| *s/2 ∧
      |beta j+gamma*(b.x j : ℝ)/2| ≤ |gamma| *s/2 := by
  have hx : alpha j-gamma*(b.y j : ℝ)/2=
      gamma*((characteristicCenter alpha beta gamma).2 j-(b.y j : ℝ))/2 := by
    dsimp only [characteristicCenter]
    field_simp [hg]
  have hy : beta j+gamma*(b.x j : ℝ)/2=
      gamma*((b.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j)/2 := by
    dsimp only [characteristicCenter]
    field_simp [hg]
    ring
  rw [hx,hy,abs_div,abs_div,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ)<2)]
  constructor
  · rw [abs_sub_comm]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnear j).2 (abs_nonneg _)) (by norm_num)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnear j).1 (abs_nonneg _)) (by norm_num)

theorem variation_near_characteristic (alpha beta : Fin 2 → ℝ) (gamma s : ℝ)
    (hg : gamma≠0) (b : Point 2) (t : ℕ)
    (hnear : ∀j, |(b.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j| ≤ s ∧
      |(b.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j| ≤ s) :
    affineWordVariation alpha beta gamma b t ≤
      2*|gamma| *s*(t : ℝ)+2*|gamma| *(t : ℝ)^2 := by
  have hX : (∑j : Fin 2,|alpha j-gamma*(b.y j : ℝ)/2|) ≤ |gamma| *s := by
    calc
      _ ≤ ∑_j : Fin 2,(|gamma| *s/2) :=
        Finset.sum_le_sum (fun j _ => (effective_coefficient_bounds alpha beta gamma s hg b hnear j).1)
      _=|gamma| *s := by simp; ring
  have hY : (∑j : Fin 2,|beta j+gamma*(b.x j : ℝ)/2|) ≤ |gamma| *s := by
    calc
      _ ≤ ∑_j : Fin 2,(|gamma| *s/2) :=
        Finset.sum_le_sum (fun j _ => (effective_coefficient_bounds alpha beta gamma s hg b hnear j).2)
      _=|gamma| *s := by simp; ring
  unfold affineWordVariation
  calc
    _ ≤ (t : ℝ)*(|gamma| *s+|gamma| *s)+2*|gamma| *(t : ℝ)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hX hY) (Nat.cast_nonneg t)) le_rfl
    _=2*|gamma| *s*(t : ℝ)+2*|gamma| *(t : ℝ)^2 := by ring

theorem quadratic_variation_shape {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hscale : 4*t ≤ s) : 2*s*t+2*t^2 ≤ s^2 := by
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hscale),
    mul_nonneg ht (sub_nonneg.mpr hscale),mul_nonneg hs ht]

/-- Tube residual control follows from original regularity and actual finite error. -/
theorem crossing_mem_characteristic_tube
    {A T : Finset (Point 2)} {B N r s : ℕ}
    (hreg : SourceRegularThrough A B N) (b : Point 2) (step : Letter 2)
    (hb : b∈A) (hout : b*step.value∉A) (hr : 1 ≤ r) (hrN : r ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ) (hg : gamma≠0)
    (hnear : ∀j, |(b.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j| ≤ (s : ℝ) ∧
      |(b.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j| ≤ (s : ℝ))
    (hscale : 4*(r+1) ≤ s)
    (hcontain : leftWordBall b (r+1) ⊆ T)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card < r^6) :
    InTube alpha beta gamma d (s : ℝ) b := by
  refine ⟨hnear,?_⟩
  have hbd := sourceRegularThrough_affine_crossing_localization
    hreg b step hb hout hr hrN alpha beta gamma d hcontain hsmall
  have hvar := variation_near_characteristic alpha beta gamma (s : ℝ) hg b (r+1) hnear
  have hsc : 4*((r+1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hscale
  have hshape := quadratic_variation_shape (Nat.cast_nonneg s) (Nat.cast_nonneg (r+1)) hsc
  have hmul := mul_le_mul_of_nonneg_left hshape (abs_nonneg gamma)
  calc
    _ ≤ affineWordVariation alpha beta gamma b (r+1) := hbd
    _ ≤ 2*|gamma| *(s : ℝ)*((r+1 : ℕ) : ℝ)+2*|gamma| *((r+1 : ℕ) : ℝ)^2 := hvar
    _ ≤ |gamma| *(s : ℝ)^2 := by nlinarith only [hmul]

/-- Every counted point is an actual inside crossing start of the same cut. -/
theorem sourceRegularThrough_boundary_concentration
    {A T S : Finset (Point 2)} {B N r s u : ℕ}
    (hreg : SourceRegularThrough A B N) (hr : 1 ≤ r) (hrN : r ≤ N)
    (hs : 1 ≤ s) (hu : 1 ≤ u) (hN : 56*s+u ≤ N)
    (alpha beta : Fin 2 → ℝ) (gamma d : ℝ) (hg : gamma≠0)
    (hscale : 4*(r+1) ≤ s)
    (hnear : ∀p∈S,∀j, |(p.x j : ℝ)-(characteristicCenter alpha beta gamma).1 j| ≤ (s : ℝ) ∧
      |(p.y j : ℝ)-(characteristicCenter alpha beta gamma).2 j| ≤ (s : ℝ))
    (hcontain : ∀p∈S,leftWordBall p (r+1) ⊆ T)
    (hsmall : B^6*(affineDisagreement A T alpha beta gamma d).card < r^6)
    (hsep : WordSeparated u S)
    (hcross : ∀p∈S,p∈A ∧ ∃step : Letter 2,p*step.value∉A) :
    S.card*u^5 ≤ B^10*(56*s+u)^5 := by
  apply sourceRegularThrough_tube_boundary_packing hreg hs hu hN alpha beta gamma d hg
    ?_ hsep hcross
  intro p hp
  obtain ⟨hpA,step,hpout⟩ := hcross p hp
  exact crossing_mem_characteristic_tube hreg p step hpA hpout hr hrN
    alpha beta gamma d hg (hnear p hp) hscale (hcontain p hp) hsmall

end
end RicciVerification.L1CharacteristicBoundaryConcentration

#print axioms RicciVerification.L1CharacteristicBoundaryConcentration.effective_coefficient_bounds
#print axioms RicciVerification.L1CharacteristicBoundaryConcentration.variation_near_characteristic
#print axioms RicciVerification.L1CharacteristicBoundaryConcentration.quadratic_variation_shape
#print axioms RicciVerification.L1CharacteristicBoundaryConcentration.crossing_mem_characteristic_tube
#print axioms RicciVerification.L1CharacteristicBoundaryConcentration.sourceRegularThrough_boundary_concentration
