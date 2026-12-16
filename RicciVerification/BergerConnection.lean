module

public import RicciVerification.BergerMetric
public import RicciVerification.BergerConnectionBridge
public import RicciVerification.HopfRoundConnection
import Mathlib.Tactic.Ring

/-!
# Actual Levi-Civita connection of the constant Berger metric

The connection is identified by the genuine metric derivative and
torsion-free uniqueness theorem. The round connection and Hopf fields
are the canonical sphere objects constructed in `HopfRoundConnection`.
The coefficients `A,B` are squared horizontal and vertical lengths.
-/

@[expose] public section

open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 200000

namespace RicciVerification.Berger

noncomputable section

open Hopf
attribute [local instance] Compact.hopfDimension

theorem roundForm_mdifferentiableAt {m : ℕ}
    {Y Z : (z : Sphere m) → TangentSpace (model m) z} {z : Sphere m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun z => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))) z)
    (hZ : MDifferentiableAt (model m) (model m).tangent
      (fun z => (⟨z, Z z⟩ : TangentBundle (model m) (Sphere m))) z) :
    MDifferentiableAt (model m) 𝓘(ℝ, ℝ)
      (fun y => roundForm y (Y y) (Z y)) z := by
  have hpushY := TauCeti.mdifferentiableAt_mvfderiv_apply
    (contMDiff_coe_sphere (E := Ambient m) (n := 2 * m + 1) (m := 2) z) le_rfl hY
  have hpushZ := TauCeti.mdifferentiableAt_mvfderiv_apply
    (contMDiff_coe_sphere (E := Ambient m) (n := 2 * m + 1) (m := 2) z) le_rfl hZ
  change MDifferentiableAt (model m) 𝓘(ℝ, Ambient m)
    (fun y => inclusionTangent y (Y y)) z at hpushY
  change MDifferentiableAt (model m) 𝓘(ℝ, Ambient m)
    (fun y => inclusionTangent y (Z y)) z at hpushZ
  have hi : ContDiff ℝ ∞ (fun q : Ambient m × Ambient m => inner ℝ q.1 q.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact (hi.contMDiff.mdifferentiableAt (by simp)).comp z (hpushY.prodMk_space hpushZ)

theorem eta_mdifferentiableAt {m : ℕ}
    {Y : (z : Sphere m) → TangentSpace (model m) z} {z : Sphere m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun z => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))) z) :
    MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (fun y => eta y (Y y)) z := by
  simpa only [roundForm_Xi] using
    roundForm_mdifferentiableAt ((contMDiff_Xi m).mdifferentiableAt (x := z) (by simp)) hY

theorem riemannianMetric_inner_pair {m : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (z : Sphere m) (u v : TangentSpace (model m) z) :
    (riemannianMetric m A B hA hB).inner z u v = pair A B (roundForm z) (eta z) u v := by
  rw [riemannianMetric_inner, pair_apply]
  rfl

theorem riemannianMetric_inner_deriv {m : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {Y Z : (z : Sphere m) → TangentSpace (model m) z} {z : Sphere m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun z => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))) z)
    (hZ : MDifferentiableAt (model m) (model m).tangent
      (fun z => (⟨z, Z z⟩ : TangentBundle (model m) (Sphere m))) z)
    (u : TangentSpace (model m) z) :
    mvfderiv (model m)
      (fun y => (riemannianMetric m A B hA hB).inner y (Y y) (Z y)) z u =
      A * (roundForm z (roundConnection m Y z u) (Z z) +
        roundForm z (Y z) (roundConnection m Z z u)) +
      (B - A) * ((roundForm z (Phi z u) (Y z) + eta z (roundConnection m Y z u)) *
        eta z (Z z) + eta z (Y z) *
          (roundForm z (Phi z u) (Z z) + eta z (roundConnection m Z z u))) := by
  have hr := roundForm_mdifferentiableAt hY hZ
  have hηY := eta_mdifferentiableAt hY
  have hηZ := eta_mdifferentiableAt hZ
  have hconstA : MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (fun _ : Sphere m => A) z :=
    mdifferentiableAt_const
  have hconstBA : MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (fun _ : Sphere m => B - A) z :=
    mdifferentiableAt_const
  have hAR := hconstA.mul hr
  have hBEta := hconstBA.mul (hηY.mul hηZ)
  have hfun : (fun y => (riemannianMetric m A B hA hB).inner y (Y y) (Z y)) =
      (fun y => A * roundForm y (Y y) (Z y) +
        (B - A) * (eta y (Y y) * eta y (Z y))) := by
    funext y
    rw [riemannianMetric_inner_pair, pair_apply]
  have hadd := congrArg (fun L => L u) (mvfderiv_fun_add hAR hBEta)
  have hAr := congrArg (fun L => L u) (TauCeti.mvfderiv_const_smul hr A)
  have hBr := congrArg (fun L => L u) (TauCeti.mvfderiv_const_smul (hηY.mul hηZ) (B - A))
  have hProd := congrArg (fun L => L u) (mvfderiv_fun_mul hηY hηZ)
  simp only [Pi.mul_def, Pi.add_def, Pi.mul_apply, Pi.add_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply] at hadd hAr hBr hProd
  rw [hfun, hadd, hAr, hBr, hProd]
  rw [roundConnection_roundForm_deriv hY hZ u,
    roundConnection_eta_deriv hY u, roundConnection_eta_deriv hZ u]
  ring

/-- The explicit perturbation of the captured round connection. -/
def connection (m : ℕ) (A B : ℝ) :
    CovariantDerivative (model m) (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun z : Sphere m => TangentSpace (model m) z) :=
  (roundConnection m).addOneForm (fun z => correction (B / A - 1) (eta z) (Phi z))

/-- The actual LC of the constructed metric, with its metric supplied explicitly. -/
def leviCivitaConnection (m : ℕ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    CovariantDerivative (model m) (EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun z : Sphere m => TangentSpace (model m) z) :=
  metricLeviCivitaConnection (riemannianMetric m A B hA hB)

/-- The genuine LC formula, valid on every differentiable vector field. -/
theorem leviCivitaConnection_apply {m : ℕ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {Y : (z : Sphere m) → TangentSpace (model m) z} {z : Sphere m}
    (hY : MDifferentiableAt (model m) (model m).tangent
      (fun z => (⟨z, Y z⟩ : TangentBundle (model m) (Sphere m))) z)
    (u : TangentSpace (model m) z) :
    leviCivitaConnection m A B hA hB Y z u = roundConnection m Y z u +
      (B / A - 1) • (eta z (Y z) • Phi z u + eta z u • Phi z (Y z)) := by
  exact metricLeviCivitaConnection_apply_contactForm (riemannianMetric m A B hA hB)
    hA.ne' (roundConnection m) (roundConnection_torsion m) roundForm eta Phi
    (fun z u v => by rw [roundForm_apply, roundForm_apply, real_inner_comm])
    Phi_skew eta_Phi (riemannianMetric_inner_pair hA hB)
    (fun hY hZ u => riemannianMetric_inner_deriv hA hB hY hZ u) hY u

end
end RicciVerification.Berger
