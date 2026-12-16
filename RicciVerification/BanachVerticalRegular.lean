module

public import TauCeti.Analysis.Normed.Lp.Finsupp
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Tactic.Linarith

/-! Actual right-regular isometric representations on arbitrary Banach lp.
Reindexing and finitely supported lp inclusion are reused with attribution
from Tau Ceti `Analysis.Normed.Lp.{Reindex,Finsupp}` (Apache 2.0,
Tau Ceti contributors). No Hilbert structure is used. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped ENNReal
namespace RicciVerification.BanachVertical
noncomputable section

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

def rightTranslationEquiv (g : G) : lp (fun _ : G => E) p ≃ₗᵢ[ℝ] lp (fun _ : G => E) p :=
  LinearIsometryEquiv.lpCongrLeft p ℝ E (Equiv.mulRight g⁻¹)

@[simp] theorem rightTranslationEquiv_apply (g h : G) (v : lp (fun _ : G => E) p) :
    rightTranslationEquiv p g v h = v (h * g) := by
  simp [rightTranslationEquiv, LinearIsometryEquiv.lpCongrLeft_apply]

/-- The actual source orientation: (T_g v)(h)=v(h*g), T_g T_k=T_(g*k). -/
def rightRegular : G →* (lp (fun _ : G => E) p ≃ₗᵢ[ℝ] lp (fun _ : G => E) p) where
  toFun := rightTranslationEquiv p
  map_one' := by
    ext v h
    simp
  map_mul' g k := by
    ext v h
    simp [mul_assoc]

@[simp] theorem rightRegular_apply (g h : G) (v : lp (fun _ : G => E) p) :
    rightRegular p g v h = v (h * g) := rightTranslationEquiv_apply p g h v

/-- Exact q-power of the actual translated lp norm equals the global
translation q-energy. The exponent is the actual lp exponent's real value. -/
theorem rightRegular_displacement_power_eq_sum (hp : 0 < p.toReal)
    (g : G) (v : lp (fun _ : G => E) p) :
    ‖rightRegular p g v - v‖^p.toReal = ∑' h : G, ‖v (h * g) - v h‖^p.toReal := by
  rw [lp.norm_rpow_eq_tsum hp]
  apply tsum_congr
  intro h
  simp

@[simp] theorem rightRegular_finsupp_apply (g h : G) (f : G →₀ E) :
    rightRegular p g (Finsupp.toLp p f) h = f (h * g) := by
  simp [rightRegular_apply]

section Displacement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Multiplication of actual isometries costs at most the sum of their
displacements at the same vector. -/
theorem representation_mul_displacement_le
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g k : G) (v : V) :
    ‖ρ (g * k) v - v‖ ≤ ‖ρ g v - v‖ + ‖ρ k v - v‖ := by
  have ht := dist_triangle (ρ g (ρ k v)) (ρ g v) v
  have he : ‖ρ g (ρ k v) - ρ g v‖ = ‖ρ k v - v‖ := by
    rw [← map_sub, (ρ g).norm_map]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, he] at ht
  simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, add_comm] using ht

/-- Inverse steps have exactly the same actual displacement norm. -/
theorem representation_inv_displacement_eq
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G) (v : V) :
    ‖ρ g⁻¹ v - v‖ = ‖ρ g v - v‖ := by
  have he := (ρ g).norm_map (ρ g⁻¹ v - v)
  rw [map_sub] at he
  have hcancel : ρ g (ρ g⁻¹ v) = v := by
    calc
      ρ g (ρ g⁻¹ v) = (ρ g * ρ g⁻¹) v := by rw [LinearIsometryEquiv.coe_mul, Function.comp_apply]
      _ = v := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [hcancel, norm_sub_rev] at he
  exact he.symm

/-- Every actual n-step repeated translation obeys the telescoping bound. -/
theorem representation_power_displacement_le
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G) (v : V) (n : ℕ) :
    ‖ρ (g^n) v - v‖ ≤ (n : ℝ) * ‖ρ g v - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := representation_mul_displacement_le ρ g (g^n) v
    rw [pow_succ']
    push_cast
    linarith

end Displacement

#print axioms rightRegular
#print axioms rightRegular_displacement_power_eq_sum
#print axioms representation_mul_displacement_le
#print axioms representation_inv_displacement_eq
#print axioms representation_power_displacement_le

end
end RicciVerification.BanachVertical
