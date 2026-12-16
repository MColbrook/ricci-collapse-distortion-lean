module

public import RicciVerification.CompactMeridian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.VectorField
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
public import TauCeti.Analysis.InnerProductSpace.Complex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Actual Hopf fields, explicit round pairing and captured canonical round
Levi-Civita connection on the genuine complex unit sphere.

Reuses TauCeti's actual sphere tangent projections, canonical round metric
and real/complex inner-product identities at pinned commit
`c7c4564a2d2b8569c6b0b754ab2de02515355909`, The Tau Ceti contributors,
Apache-2.0; license text is retained at `LICENSES/Apache-2.0.txt`. -/

@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Hopf
noncomputable section
abbrev Ambient (m : ℕ) := Compact.HopfAmbient m
abbrev Sphere (m : ℕ) := Compact.HopfSphere m
abbrev model (m : ℕ) := 𝓡 (2 * m + 1)
attribute [local instance] Compact.hopfDimension

def inclusionTangent {m : ℕ} (z : Sphere m) :
    TangentSpace (model m) z →L[ℝ] Ambient m := Compact.hopfInclusionTangent z

def roundForm {m : ℕ} (z : Sphere m) :
    TangentSpace (model m) z →L[ℝ] TangentSpace (model m) z →L[ℝ] ℝ :=
  (innerSL ℝ : Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ).bilinearComp
    (inclusionTangent z) (inclusionTangent z)

@[simp] theorem roundForm_apply {m : ℕ} (z : Sphere m) (v w : TangentSpace (model m) z) :
    roundForm z v w = inner ℝ (inclusionTangent z v) (inclusionTangent z w) := rfl

theorem roundForm_eq_inner {m : ℕ} (z : Sphere m) (v w : TangentSpace (model m) z) :
    roundForm z v w = inner ℝ v w :=
  (TauCeti.inner_tangentSpace_sphere z v w).symm

def eta {m : ℕ} (z : Sphere m) : TangentSpace (model m) z →L[ℝ] ℝ :=
  (innerSL ℝ (Complex.I • (z : Ambient m))).comp (inclusionTangent z)

@[simp] theorem eta_apply {m : ℕ} (z : Sphere m) (v : TangentSpace (model m) z) :
    eta z v = inner ℝ (Complex.I • (z : Ambient m)) (inclusionTangent z v) := rfl

theorem eta_eq_compact {m : ℕ} (z : Sphere m) (v : TangentSpace (model m) z) :
    eta z v = Compact.hopfOneForm z v := rfl

def Xi {m : ℕ} (z : Sphere m) : TangentSpace (model m) z := Compact.hopfCircleTangent z

theorem Xi_inclusion {m : ℕ} (z : Sphere m) :
    inclusionTangent z (Xi z) = Complex.I • (z : Ambient m) :=
  Compact.hopfCircleTangent_inclusion z

theorem inner_I_both {m : ℕ} (v w : Ambient m) :
    inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w :=
  TauCeti.real_inner_smul_smul_of_norm_eq_one Complex.norm_I v w

theorem inner_I_skew {m : ℕ} (v w : Ambient m) :
    inner ℝ (Complex.I • v) w = -inner ℝ v (Complex.I • w) :=
  TauCeti.real_inner_I_smul_left (inner_I_both (m := m)) v w

theorem radius_inner_tangent {m : ℕ} (z : Sphere m) (v : TangentSpace (model m) z) :
    inner ℝ (z : Ambient m) (inclusionTangent z v) = 0 :=
  TauCeti.inner_coe_mvfderiv_subtypeVal_sphere z v

def Phi {m : ℕ} (z : Sphere m) :
    TangentSpace (model m) z →L[ℝ] TangentSpace (model m) z :=
  (TauCeti.sphereTangentProj z).comp (Complex.I • inclusionTangent z)

theorem Phi_inclusion {m : ℕ} (z : Sphere m) (v : TangentSpace (model m) z) :
    inclusionTangent z (Phi z v) =
      Complex.I • inclusionTangent z v + eta z v • (z : Ambient m) := by
  have hr : inner ℝ (z : Ambient m) (Complex.I • inclusionTangent z v) = -eta z v := by
    have h := inner_I_skew (z : Ambient m) (inclusionTangent z v)
    rw [eta_apply]
    linarith
  change mvfderiv (model m) (Subtype.val : Sphere m → Ambient m) z
    (TauCeti.sphereTangentProj z (Complex.I • inclusionTangent z v)) = _
  rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.mfderiv_subtypeVal_sphereTangentProj,
    hr, neg_smul, sub_neg_eq_add]

theorem eta_Xi {m : ℕ} (z : Sphere m) : eta z (Xi z) = 1 := by
  rw [eta_apply, Xi_inclusion]
  exact Compact.hopfCircle_inner_self z

theorem roundForm_Xi {m : ℕ} (z : Sphere m) (v : TangentSpace (model m) z) :
    roundForm z (Xi z) v = eta z v := by rw [roundForm_apply, Xi_inclusion, eta_apply]

theorem roundForm_Xi_Xi {m : ℕ} (z : Sphere m) : roundForm z (Xi z) (Xi z) = 1 := by
  rw [roundForm_Xi, eta_Xi]

theorem eta_Phi {m : ℕ} (z : Sphere m) (v : TangentSpace (model m) z) :
    eta z (Phi z v) = 0 := by
  have hp : inner ℝ (Complex.I • (z : Ambient m)) (z : Ambient m) = 0 := by
    rw [real_inner_comm]
    exact Compact.hopfCircle_perpendicular z
  rw [eta_apply, Phi_inclusion, inner_add_right, real_inner_smul_right,
    inner_I_both, radius_inner_tangent, hp]
  ring

theorem Phi_Xi {m : ℕ} (z : Sphere m) : Phi z (Xi z) = 0 := by
  apply injective_mvfderiv_subtypeVal_sphere (n := 2 * m + 1) z
  change inclusionTangent z (Phi z (Xi z)) = inclusionTangent z 0
  rw [Phi_inclusion, Xi_inclusion, eta_Xi, smul_smul, Complex.I_mul_I,
    neg_one_smul, one_smul, map_zero, neg_add_cancel]

theorem Phi_sq {m : ℕ} (z : Sphere m) (v : TangentSpace (model m) z) :
    Phi z (Phi z v) = -v + eta z v • Xi z := by
  apply injective_mvfderiv_subtypeVal_sphere (n := 2 * m + 1) z
  change inclusionTangent z (Phi z (Phi z v)) = inclusionTangent z (-v + eta z v • Xi z)
  rw [Phi_inclusion, eta_Phi, zero_smul, add_zero, Phi_inclusion,
    map_add, map_neg, map_smul, Xi_inclusion, smul_add]
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [smul_comm Complex.I (eta z v)]

theorem Phi_skew {m : ℕ} (z : Sphere m) (v w : TangentSpace (model m) z) :
    roundForm z (Phi z v) w = -roundForm z v (Phi z w) := by
  have hv : inner ℝ (inclusionTangent z v) (z : Ambient m) = 0 := by
    rw [real_inner_comm, radius_inner_tangent]
  rw [roundForm_apply, roundForm_apply, Phi_inclusion, Phi_inclusion,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    radius_inner_tangent, hv, inner_I_skew]
  ring

theorem Phi_roundForm {m : ℕ} (z : Sphere m) (v w : TangentSpace (model m) z) :
    roundForm z (Phi z v) (Phi z w) = roundForm z v w - eta z v * eta z w := by
  rw [Phi_skew, Phi_sq, map_add, map_neg, map_smul]
  have hxi : roundForm z v (Xi z) = eta z v := by
    rw [roundForm_apply, Xi_inclusion, real_inner_comm]
    rfl
  rw [hxi]
  ring

/-- Captures the actual canonical round LC before later Berger instances. -/
def roundConnection (m : ℕ) :
    CovariantDerivative (model m) (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun z : Sphere m => TangentSpace (model m) z) :=
  CovariantDerivative.leviCivitaConnection (model m) (Sphere m)

#print axioms Phi_inclusion
#print axioms eta_Xi
#print axioms eta_Phi
#print axioms Phi_Xi
#print axioms Phi_sq
#print axioms Phi_skew
#print axioms Phi_roundForm
#print axioms roundConnection

end
end RicciVerification.Hopf
