module

public import RicciVerification.CompactMeridianIsometry

/-! Genuine smooth inclusions of the latitude and Hopf fibres, with actual
manifold differentials and exact induced metrics. -/
@[expose] public section
open Bundle TauCeti.Manifold
open scoped BigOperators Bundle ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace RicciVerification.Compact
noncomputable section
attribute [local instance] poleDimension hopfDimension angularDimension

 def angularParameter {p m : ℕ} (s : ℝ) (z : HopfSphere m) (x : Cartesian.RoundSphere p) :
    MeridianDomain p m := ((s, z), x)

 theorem angularParameter_contMDiff {p m : ℕ} (s : ℝ) (z : HopfSphere m) :
    ContMDiff (𝓡 p) (meridianModel p m) ∞ (@angularParameter p m s z) :=
  contMDiff_const.prodMk contMDiff_id

 theorem angularParameter_mfderiv {p m : ℕ} (s : ℝ) (z : HopfSphere m)
    (x : Cartesian.RoundSphere p) (v : TangentSpace (𝓡 p) x) :
    mfderiv (𝓡 p) (meridianModel p m) (angularParameter s z) x v = ((0, 0), v) := by
  have h := (mdifferentiableAt_const (I := 𝓡 p) (I' := meridianBaseModel m)
    (c := (s, z)) (x := x)).mfderiv_prodMk_apply mdifferentiableAt_id v
  convert! h using 1 <;> simp [mfderiv_const, mfderiv_id] <;> rfl

 def angularMap {p m : ℕ} (S s : ℝ) (z : HopfSphere m) (x : Cartesian.RoundSphere p) :
    Manifold p m := meridianSphereMap S (angularParameter s z x)

 theorem angularMap_contMDiff {p m : ℕ} (S s : ℝ) (z : HopfSphere m) :
    ContMDiff (𝓡 p) (model p m) ∞ (@angularMap p m S s z) :=
  (meridianSphereMap_contMDiff p m S).comp (angularParameter_contMDiff s z)

 theorem angularMap_mfderiv {p m : ℕ} (S s : ℝ) (z : HopfSphere m)
    (x : Cartesian.RoundSphere p) (v : TangentSpace (𝓡 p) x) :
    mfderiv (𝓡 p) (model p m) (angularMap S s z) x v =
      mfderiv (meridianModel p m) (model p m) (meridianSphereMap S)
        (angularParameter s z x) ((0, 0), v) := by
  have h := mfderiv_comp_apply x
    ((meridianSphereMap_contMDiff p m S).mdifferentiableAt (x := angularParameter s z x) (by simp))
    ((angularParameter_contMDiff s z).mdifferentiableAt (x := x) (by simp)) v
  rw [angularParameter_mfderiv] at h
  exact h

 theorem angularMap_metric {p m : ℕ} {S : ℝ} (hS : 0 < S) (s : ℝ)
    (z : HopfSphere m) (x : Cartesian.RoundSphere p) (v w : TangentSpace (𝓡 p) x) :
    (riemannianMetric p m S hS).inner (angularMap S s z x)
      (mfderiv (𝓡 p) (model p m) (angularMap S s z) x v)
      (mfderiv (𝓡 p) (model p m) (angularMap S s z) x w) =
      paperF (meridianRadius S s) ^ 2 * Cartesian.roundBilinearForm x v w := by
  rw [angularMap_mfderiv, angularMap_mfderiv]
  have h := riemannianMetric_meridian_pullback hS (angularParameter s z x)
    ((0, 0), v) ((0, 0), w)
  simpa [angularMap, angularParameter, hopfHorizontalForm, hopfOneForm, hopfInclusionTangent] using h

 def hopfParameter {p m : ℕ} (s : ℝ) (x : Cartesian.RoundSphere p) (z : HopfSphere m) :
    MeridianDomain p m := ((s, z), x)

 theorem hopfParameter_contMDiff {p m : ℕ} (s : ℝ) (x : Cartesian.RoundSphere p) :
    ContMDiff (𝓡 (2 * m + 1)) (meridianModel p m) ∞ (@hopfParameter p m s x) :=
  (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const

 theorem hopfParameter_mfderiv {p m : ℕ} (s : ℝ) (x : Cartesian.RoundSphere p)
    (z : HopfSphere m) (v : TangentSpace (𝓡 (2 * m + 1)) z) :
    mfderiv (𝓡 (2 * m + 1)) (meridianModel p m) (hopfParameter s x) z v = ((0, v), 0) := by
  have h₁ : MDifferentiableAt (𝓡 (2 * m + 1)) (meridianBaseModel m)
      (fun z : HopfSphere m => (s, z)) z := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h₂ := h₁.mfderiv_prodMk_apply
    (mdifferentiableAt_const (I := 𝓡 (2 * m + 1)) (I' := 𝓡 p) (c := x)) v
  have h₃ := (mdifferentiableAt_const (I := 𝓡 (2 * m + 1)) (I' := 𝓘(ℝ, ℝ))
    (c := s) (x := z)).mfderiv_prodMk_apply mdifferentiableAt_id v
  calc
    _ = (mfderiv (𝓡 (2 * m + 1)) (meridianBaseModel m) (fun z : HopfSphere m => (s, z)) z v,
        mfderiv (𝓡 (2 * m + 1)) (𝓡 p) (fun _ : HopfSphere m => x) z v) := h₂
    _ = _ := by
      apply Prod.ext
      · convert! h₃ using 1 <;> simp [mfderiv_const, mfderiv_id]
      · rw [mfderiv_const]
        rfl

 def hopfMap {p m : ℕ} (S s : ℝ) (x : Cartesian.RoundSphere p) (z : HopfSphere m) :
    Manifold p m := meridianSphereMap S (hopfParameter s x z)

 theorem hopfMap_contMDiff {p m : ℕ} (S s : ℝ) (x : Cartesian.RoundSphere p) :
    ContMDiff (𝓡 (2 * m + 1)) (model p m) ∞ (@hopfMap p m S s x) :=
  (meridianSphereMap_contMDiff p m S).comp (hopfParameter_contMDiff s x)

 theorem hopfMap_mfderiv {p m : ℕ} (S s : ℝ) (x : Cartesian.RoundSphere p)
    (z : HopfSphere m) (v : TangentSpace (𝓡 (2 * m + 1)) z) :
    mfderiv (𝓡 (2 * m + 1)) (model p m) (hopfMap S s x) z v =
      mfderiv (meridianModel p m) (model p m) (meridianSphereMap S)
        (hopfParameter s x z) ((0, v), 0) := by
  have h := mfderiv_comp_apply z
    ((meridianSphereMap_contMDiff p m S).mdifferentiableAt (x := hopfParameter s x z) (by simp))
    ((hopfParameter_contMDiff s x).mdifferentiableAt (x := z) (by simp)) v
  rw [hopfParameter_mfderiv] at h
  exact h

 theorem hopfMap_metric {p m : ℕ} {S : ℝ} (hS : 0 < S) (s : ℝ)
    (x : Cartesian.RoundSphere p) (z : HopfSphere m) (v w : TangentSpace (𝓡 (2 * m + 1)) z) :
    (riemannianMetric p m S hS).inner (hopfMap S s x z)
      (mfderiv (𝓡 (2 * m + 1)) (model p m) (hopfMap S s x) z v)
      (mfderiv (𝓡 (2 * m + 1)) (model p m) (hopfMap S s x) z w) =
      (paperA (meridianRadius S s) ^ 2 / κ S) * hopfHorizontalForm z v w +
      ((paperB (meridianRadius S s) + κ S) ^ 2 / (4 * κ S ^ 2)) *
        (hopfOneForm z v * hopfOneForm z w) := by
  rw [hopfMap_mfderiv, hopfMap_mfderiv]
  have h := riemannianMetric_meridian_pullback hS (hopfParameter s x z)
    ((0, v), 0) ((0, w), 0)
  simpa [hopfMap, hopfParameter, Cartesian.roundBilinearForm] using h

#print axioms angularMap_mfderiv
#print axioms angularMap_metric
#print axioms hopfMap_mfderiv
#print axioms hopfMap_metric

end
end RicciVerification.Compact