module

public import RicciVerification.VariableBergerMetric

/-! Actual native varying-Berger metric and canonical radial/product fields. -/
@[expose] public section
open Bundle CovariantDerivative TauCeti.Manifold
open scoped BigOperators ContDiff Manifold TauCeti
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.VariableBerger
noncomputable section
attribute [local instance] Compact.hopfDimension

def inclusion {m : ℕ} (q : Space m) : Ambient m := (q.1, q.2)

theorem inclusion_contMDiff (m : ℕ) :
    ContMDiff (model m) 𝓘(ℝ, Ambient m) ∞ (@inclusion m) :=
  contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

theorem inclusion_mvfderiv {m : ℕ} (q : Space m) (v : TangentSpace (model m) q) :
    mvfderiv (model m) inclusion q v = (v.1, Hopf.inclusionTangent q.2 v.2) := by
  have hr : MDifferentiableAt (model m) 𝓘(ℝ, ℝ) (Prod.fst : Space m → ℝ) q :=
    mdifferentiableAt_fst
  have hh : MDifferentiableAt (model m) 𝓘(ℝ, Hopf.Ambient m)
      (fun q : Space m => (q.2 : Hopf.Ambient m)) q :=
    ((contMDiff_coe_sphere (n := 2 * m + 1) (m := 1)).comp contMDiff_snd).mdifferentiableAt one_ne_zero
  have hp := hr.mvfderiv_prodMk_apply hh v
  calc
    _ = (mvfderiv (model m) Prod.fst q v,
        mvfderiv (model m) (fun q : Space m => (q.2 : Hopf.Ambient m)) q v) := by
      convert! hp using 1
    _ = _ := by
      apply Prod.ext
      · change mfderiv (model m) 𝓘(ℝ, ℝ) Prod.fst q v = _
        rw [mfderiv_fst]
        rfl
      · change mvfderiv (model m) ((Subtype.val : Hopf.Sphere m → Hopf.Ambient m) ∘ Prod.snd) q v = _
        rw [TauCeti.mvfderiv_comp_snd_apply]
        rfl

theorem inclusion_injective_mfderiv {m : ℕ} (q : Space m) :
    Function.Injective (mfderiv (model m) 𝓘(ℝ, Ambient m) inclusion q) := by
  apply TauCeti.injective_mvfderiv_iff.mp
  intro v w h
  rw [inclusion_mvfderiv, inclusion_mvfderiv] at h
  have hr : v.1 = w.1 := congrArg (fun x : ℝ × Hopf.Ambient m => x.1) h
  have hh : Hopf.inclusionTangent q.2 v.2 = Hopf.inclusionTangent q.2 w.2 :=
    congrArg (fun x : ℝ × Hopf.Ambient m => x.2) h
  exact Prod.ext hr (injective_mvfderiv_subtypeVal_sphere q.2 hh)

def riemannianMetric (m : ℕ) (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r) :
    ContMDiffRiemannianMetric (model m) ∞ (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun q : Space m => TangentSpace (model m) q) :=
  (ambientMetric m A B hA hB hAp hBp).pullback inclusion
    (by simpa using inclusion_contMDiff m) inclusion_injective_mfderiv

theorem riemannianMetric_inner {m : ℕ} (A B : ℝ → ℝ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAp : ∀ r, 0 < A r) (hBp : ∀ r, 0 < B r)
    (q : Space m) (v w : TangentSpace (model m) q) :
    (riemannianMetric m A B hA hB hAp hBp).inner q v w =
      v.1 * w.1 + A q.1 * Hopf.roundForm q.2 v.2 w.2 +
        (B q.1 - A q.1) * (Hopf.eta q.2 v.2 * Hopf.eta q.2 w.2) := by
  rw [riemannianMetric, ContMDiffRiemannianMetric.pullback_inner]
  change ambientTensor A B (inclusion q) (mvfderiv (model m) inclusion q v)
    (mvfderiv (model m) inclusion q w) = _
  rw [inclusion_mvfderiv, inclusion_mvfderiv, ambientTensor_apply,
    Berger.ambientTensor_apply]
  dsimp only [inclusion]
  rw [Compact.hopfCircle_inner_self]
  simp only [Hopf.roundForm_apply, Hopf.eta_apply, Berger.ambientEta_apply]
  ring

def referenceConnection (m : ℕ) :
    CovariantDerivative (model m) (ℝ × EuclideanSpace ℝ (Fin (2 * m + 1)))
      (fun q : Space m => TangentSpace (model m) q) :=
  CovariantDerivative.leviCivitaConnection (model m) (Space m)

def radialField {m : ℕ} (q : Space m) : TangentSpace (model m) q := (1, 0)
def liftField {m : ℕ} (Y : (z : Hopf.Sphere m) → TangentSpace (Hopf.model m) z)
    (q : Space m) : TangentSpace (model m) q := (0, Y q.2)

#print axioms inclusion_injective_mfderiv
#print axioms riemannianMetric
#print axioms riemannianMetric_inner
#print axioms referenceConnection

end
end RicciVerification.VariableBerger
