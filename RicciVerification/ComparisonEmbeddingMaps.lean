module

public import RicciVerification.ComparisonRadialEmbedding
public import RicciVerification.ComparisonMetric
public import RicciVerification.CompactHeightBound

/-! The genuine global smooth latitude coordinate of the comparison
Euclidean embedding. Its actual differential decreases the comparison
first-factor metric, including both poles. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.angularDimension

def latitudeAmbientMap {p : ℕ} (S : ℝ) (q : PoleAmbient p) : Cartesian.AngularAmbient p :=
  radialContraction (S • Compact.poleTail p q)

def latitudeAmbientDerivative {p : ℕ} (S : ℝ) (q : PoleAmbient p) :
    PoleAmbient p →L[ℝ] Cartesian.AngularAmbient p :=
  (radialContractionDerivative (S • Compact.poleTail p q)).comp (S • Compact.poleTail p)

theorem latitudeAmbientMap_contDiff (p : ℕ) (S : ℝ) :
    ContDiff ℝ ∞ (@latitudeAmbientMap p S) :=
  radialContraction_contDiff.comp (S • Compact.poleTail p).contDiff

theorem latitudeAmbientMap_hasFDerivAt {p : ℕ} (S : ℝ) (q : PoleAmbient p) :
    HasFDerivAt (latitudeAmbientMap S) (latitudeAmbientDerivative S q) q :=
  (radialContraction_hasFDerivAt (S • Compact.poleTail p q)).comp q
    (S • Compact.poleTail p).hasFDerivAt

theorem radialU_scaledTail {p : ℕ} (S : ℝ) (q : PoleAmbient p) :
    radialU (S • Compact.poleTail p q) = Compact.compactU S (q,(0 : Compact.HopfAmbient 0)) := by
  rw [radialU, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  change 1+S^2*‖Compact.poleTail p q‖^2 = 1+Compact.latitudeSquared S (q,(0 : Compact.HopfAmbient 0))
  rw [Compact.latitudeSquared_eq_tail_norm]

theorem latitudeAmbientDerivative_energy_le {p : ℕ} (S : ℝ) (q v : PoleAmbient p) :
    ‖latitudeAmbientDerivative S q v‖^2 ≤ poleTensor S q v v := by
  have h := radialContractionDerivative_norm_sq_le
    (S • Compact.poleTail p q) (S • Compact.poleTail p v)
  rw [radialU_scaledTail] at h
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  have ht : ‖Compact.poleTail p v‖^2 ≤ inner ℝ v v := by
    have hs := Compact.pole_inner_tail v v
    simp only [real_inner_self_eq_norm_sq] at hs ⊢
    nlinarith only [hs, sq_nonneg (v 0)]
  have hd : 0 ≤ S^2*Compact.D S (q,(0 : Compact.HopfAmbient 0)) :=
    mul_nonneg (sq_nonneg S) (Compact.D_pos S _).le
  have htail := mul_le_mul_of_nonneg_left ht hd
  have hk : 0 ≤ (S^4*Compact.K S (q,(0 : Compact.HopfAmbient 0)))*(v 0*v 0) :=
    mul_nonneg (mul_nonneg (by positivity) (Compact.K_pos S _).le) (mul_self_nonneg _)
  rw [poleTensor_apply]
  change ‖radialContractionDerivative (S • Compact.poleTail p q) (S • Compact.poleTail p v)‖^2 ≤ _
  change _ ≤ (Compact.D S (q,(0 : Compact.HopfAmbient 0)))*(S^2*‖Compact.poleTail p v‖^2) at h
  nlinarith only [h,htail,hk]

def poleLatitudeMap {p : ℕ} (S : ℝ) (q : PoleSphere p) : Cartesian.AngularAmbient p :=
  latitudeAmbientMap S (q : PoleAmbient p)

theorem poleLatitudeMap_contMDiff (p : ℕ) (S : ℝ) :
    ContMDiff (𝓡 (p+1)) 𝓘(ℝ,Cartesian.AngularAmbient p) ∞ (@poleLatitudeMap p S) :=
  (latitudeAmbientMap_contDiff p S).contMDiff.comp contMDiff_coe_sphere

theorem poleLatitudeMap_mvfderiv {p : ℕ} (S : ℝ) (q : PoleSphere p)
    (u : TangentSpace (𝓡 (p+1)) q) :
    mvfderiv (𝓡 (p+1)) (poleLatitudeMap S) q u = latitudeAmbientDerivative S q
      (mvfderiv (𝓡 (p+1)) (Subtype.val : PoleSphere p → PoleAmbient p) q u) := by
  have hf := latitudeAmbientMap_hasFDerivAt S (q : PoleAmbient p)
  have hi := ((contMDiff_coe_sphere (n := p+1) (m := 1)).mdifferentiableAt
    (x := q) one_ne_zero)
  change mvfderiv (𝓡 (p+1)) (latitudeAmbientMap S ∘
    (Subtype.val : PoleSphere p → PoleAmbient p)) q u = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := (Subtype.val : PoleSphere p → PoleAmbient p)) (x := q) hf.differentiableAt hi,
    hf.fderiv]

theorem poleLatitudeMap_energy_le {p : ℕ} {S : ℝ} (hS : 0 < S) (q : PoleSphere p)
    (u : TangentSpace (𝓡 (p+1)) q) :
    ‖mvfderiv (𝓡 (p+1)) (poleLatitudeMap S) q u‖^2 ≤ (poleMetric p S hS).inner q u u := by
  rw [poleLatitudeMap_mvfderiv S q u, poleMetric_inner hS q u u]
  exact latitudeAmbientDerivative_energy_le S (q : PoleAmbient p)
    (mvfderiv (𝓡 (p+1)) (Subtype.val : PoleSphere p → PoleAmbient p) q u)

/-- The global coordinate is exactly H_S(s)θ in the source meridian chart. -/
theorem poleLatitudeMap_latitudeSphere {p : ℕ} (S s : ℝ) (u : Cartesian.RoundSphere p) :
    poleLatitudeMap S (Compact.latitudeSphere S (s,u)) =
      paperF (Compact.meridianRadius S s) • (u : Cartesian.AngularAmbient p) := by
  unfold poleLatitudeMap latitudeAmbientMap radialContraction
  rw [radialU_scaledTail]
  change (Compact.compactU S (Compact.latitudeMap S (s,(u : Cartesian.AngularAmbient p)),
    (0 : Compact.HopfAmbient 0)))^(-(1 : ℝ)/4) •
      (S • Compact.poleTail p (Compact.latitudeMap S (s,(u : Cartesian.AngularAmbient p)))) = _
  rw [Compact.compactU_latitudeMap]
  have ht : Compact.poleTail p (Compact.latitudeMap S (s,(u : Cartesian.AngularAmbient p))) =
      Real.sin (Compact.θ S s) • (u : Cartesian.AngularAmbient p) := by
    ext i
    simp only [Compact.poleTail_apply, Compact.latitudeMap, Compact.poleAssemble_succ]
  rw [ht, smul_smul, smul_smul]
  unfold paperF Compact.meridianRadius
  congr 1
  ring

end
end RicciVerification.Comparison
