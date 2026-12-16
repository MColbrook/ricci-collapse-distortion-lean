module

public import RicciVerification.BlowdownSphereProduct
public import RicciVerification.InfiniteBlowdownCoordinates
public import RicciVerification.SphereChordBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absolute Euclidean distortion for the genuine finite round-product
limits. The actual arc/path metric is compared with the standard scaled
sphere inclusion and the literal Euclidean L2 concatenation. The exact
constant pi/2 is independent of every dimension and radius. Reuses the
separately reviewed chord upper bound and Mathlib's kernel-proved cosine
lower bound, norm/inner identities and finite-coordinate isometries. -/
@[expose] public section
open InnerProductGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace RicciVerification.Blowdown
noncomputable section

 theorem unit_chord_le_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : ‖x‖=1) (hy : ‖y‖=1) : ‖x-y‖≤angle x y := by
  have he : ‖x-y‖^2=2-2*Real.cos (angle x y) := by
    rw [norm_sub_pow_two_real,hx,hy,inner_eq_cos_angle_of_norm_eq_one hx hy]
    ring
  have hc := Real.one_sub_sq_div_two_le_cos (x := angle x y)
  apply (sq_le_sq₀ (norm_nonneg _) (angle_nonneg x y)).mp
  nlinarith only [he,hc]

 abbrev SphereFlatTarget (p m : ℕ) := InfiniteFlatSpace (p+1) m

 theorem sphereFlatTarget_finrank (p m : ℕ) :
    Module.finrank ℝ (SphereFlatTarget p m)=p+2*m+3 := by
  simp [SphereFlatTarget,InfiniteFlatSpace]
  omega

 def sphereProductChordEmbedding (p m : ℕ) (σ : ℝ) (q : SphereProductSpace p m) :
    SphereFlatTarget p m := infiniteCoordinates (p+1) m (q.1,σ • (q.2 : Cartesian.AngularAmbient p))

 theorem sphereProductChordEmbedding_dist_sq {p m : ℕ} {σ : ℝ} (hσ : 0<σ)
    (x y : SphereProductSpace p m) :
    dist (sphereProductChordEmbedding p m σ x) (sphereProductChordEmbedding p m σ y)^2=
      (dist x.1 y.1)^2+(σ*‖(x.2 : Cartesian.AngularAmbient p)-(y.2 : Cartesian.AngularAmbient p)‖)^2 := by
  change ‖infiniteCoordinates (p+1) m (x.1,σ • (x.2 : Cartesian.AngularAmbient p))-
    infiniteCoordinates (p+1) m (y.1,σ • (y.2 : Cartesian.AngularAmbient p))‖^2=_
  rw [←map_sub,←real_inner_self_eq_norm_sq,infiniteCoordinates_inner]
  change inner ℝ (x.1-y.1) (x.1-y.1)+
    inner ℝ (σ • (x.2 : Cartesian.AngularAmbient p)-σ • (y.2 : Cartesian.AngularAmbient p))
      (σ • (x.2 : Cartesian.AngularAmbient p)-σ • (y.2 : Cartesian.AngularAmbient p))=_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,←smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hσ]
  rfl

 theorem sphereProductChordEmbedding_bounds {p m : ℕ} (hp : p≠0) {σ : ℝ} (hσ : 0<σ)
    (x y : SphereProductSpace p m) :
    dist (sphereProductChordEmbedding p m σ x) (sphereProductChordEmbedding p m σ y)≤
      @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y ∧
    @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y≤
      (Real.pi/2)*dist (sphereProductChordEmbedding p m σ x) (sphereProductChordEmbedding p m σ y) := by
  let d : ℝ := @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y
  let e : ℝ := dist (sphereProductChordEmbedding p m σ x) (sphereProductChordEmbedding p m σ y)
  let c : ℝ := σ*‖(x.2 : Cartesian.AngularAmbient p)-(y.2 : Cartesian.AngularAmbient p)‖
  let a : ℝ := σ*angle (x.2 : Cartesian.AngularAmbient p) (y.2 : Cartesian.AngularAmbient p)
  let k : ℝ := Real.pi/2
  have hk : 1≤k := Real.one_le_pi_div_two
  have hk0 : 0≤k := by linarith only [hk]
  have hc0 : 0≤c := mul_nonneg hσ.le (norm_nonneg _)
  have ha0 : 0≤a := mul_nonneg hσ.le (angle_nonneg _ _)
  have hd0 : 0≤d := @dist_nonneg (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace _ _
  have he0 : 0≤e := dist_nonneg
  have hca : c≤a := mul_le_mul_of_nonneg_left
    (unit_chord_le_angle _ _ (norm_eq_of_mem_sphere x.2) (norm_eq_of_mem_sphere y.2)) hσ.le
  have hac : a≤k*c := by
    have hh := mul_le_mul_of_nonneg_left
      (Geometry.angle_le_pi_half_chord _ _ (norm_eq_of_mem_sphere x.2) (norm_eq_of_mem_sphere y.2)) hσ.le
    change σ*angle (x.2 : Cartesian.AngularAmbient p) (y.2 : Cartesian.AngularAmbient p)≤
      (Real.pi/2)*(σ*‖(x.2 : Cartesian.AngularAmbient p)-(y.2 : Cartesian.AngularAmbient p)‖)
    nlinarith only [hh]
  have hs : d^2=(dist x.1 y.1)^2+a^2 := by
    dsimp only [d,a]
    rw [sphereProductPathMetric_dist hp hσ,Real.sq_sqrt (by positivity)]
  have ht : e^2=(dist x.1 y.1)^2+c^2 := sphereProductChordEmbedding_dist_sq hσ x y
  have hca2 : c^2≤a^2 := pow_le_pow_left₀ hc0 hca 2
  have hac2 : a^2≤k^2*c^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ ha0 hac 2
  have hb : (dist x.1 y.1)^2≤k^2*(dist x.1 y.1)^2 := by
    have hk2 : 1≤k^2 := by nlinarith only [hk]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk2 (sq_nonneg (dist x.1 y.1))
  constructor
  · apply (sq_le_sq₀ he0 hd0).mp
    nlinarith only [hs,ht,hca2]
  · apply (sq_le_sq₀ hd0 (mul_nonneg hk0 he0)).mp
    nlinarith only [hs,ht,hac2,hb]

 theorem finite_sphere_euclidean_embedding {p m : ℕ} (hp : p≠0) {σ : ℝ} (hσ : 0<σ) :
    ∃f : SphereProductSpace p m → SphereFlatTarget p m,Function.Injective f ∧
      ∀x y,@dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y≤dist (f x) (f y) ∧
        dist (f x) (f y)≤(Real.pi/2)*@dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y := by
  let f : SphereProductSpace p m → SphereFlatTarget p m := fun q => (Real.pi/2) • sphereProductChordEmbedding p m σ q
  have hπ : 0<Real.pi/2 := by positivity
  have hd (x y : SphereProductSpace p m) :
      dist (f x) (f y)=(Real.pi/2)*dist (sphereProductChordEmbedding p m σ x) (sphereProductChordEmbedding p m σ y) := by
    change ‖(Real.pi/2) • sphereProductChordEmbedding p m σ x-
      (Real.pi/2) • sphereProductChordEmbedding p m σ y‖=_
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hπ]
    rfl
  have hb (x y : SphereProductSpace p m) :
      @dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y≤dist (f x) (f y) ∧
      dist (f x) (f y)≤(Real.pi/2)*@dist (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toDist x y := by
    rw [hd]
    have hh := sphereProductChordEmbedding_bounds hp hσ x y
    exact ⟨hh.2,mul_le_mul_of_nonneg_left hh.1 hπ.le⟩
  refine ⟨f,?_,hb⟩
  intro x y he
  have hh := (hb x y).1
  rw [he,dist_self] at hh
  exact (@dist_eq_zero (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ) x y).mp
    (le_antisymm hh (@dist_nonneg (SphereProductSpace p m) (sphereProductPathMetric hp m σ hσ).toPseudoMetricSpace x y))

#print axioms unit_chord_le_angle
#print axioms sphereFlatTarget_finrank
#print axioms sphereProductChordEmbedding_dist_sq
#print axioms sphereProductChordEmbedding_bounds
#print axioms finite_sphere_euclidean_embedding
end
end RicciVerification.Blowdown