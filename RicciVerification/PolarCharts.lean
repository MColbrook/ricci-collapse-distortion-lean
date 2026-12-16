module

public import RicciVerification.PolarMetric
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp

/-!
# Genuine polar charts using the standard unit sphere

The angular manifold is Mathlib's standard `Metric.sphere` in the Euclidean
inner-product space of dimension `p+1`, with its standard analytic
stereographic atlas and model `𝓡 p`. It is not a new sphere type defined
only by polynomial constraints. Its default subtype distance is a chord
distance; no claim identifies that distance with the round length distance.

The polar diffeomorphism below uses the standard sphere manifold and the
positive-radius open interval. It maps onto the actual Cartesian nonaxis
open subset of the paper's manifold.

The standard sphere atlas and smooth inclusion are reused from Mathlib,
`Geometry/Manifold/Instances/Sphere.lean` (Heather Macbeth, Apache-2.0).
The Euclidean-to-coordinate continuous linear equivalence and norm
normalization facts are also reused from Mathlib. License text is retained
at `LICENSES/Apache-2.0.txt`.
-/

@[expose] public section

open scoped BigOperators ContDiff Manifold Topology
open TopologicalSpace

set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

namespace RicciVerification.Cartesian

noncomputable section

abbrev AngularAmbient (p : ℕ) := EuclideanSpace ℝ (Fin (p + 1))

/-- The standard analytic unit sphere, with Mathlib's standard manifold structure. -/
abbrev RoundSphere (p : ℕ) := Metric.sphere (0 : AngularAmbient p) 1

local instance angularAmbientDimension (p : ℕ) :
    Fact (Module.finrank ℝ (AngularAmbient p) = p + 1) := ⟨by simp [AngularAmbient]⟩

abbrev GroupCoordinates (m : ℕ) := (Fin m → ℝ) × ((Fin m → ℝ) × ℝ)

def positiveRadii : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩

def nonaxis (p m : ℕ) : Opens (Space p m) :=
  ⟨{q | q.1 ≠ 0}, isOpen_ne.preimage continuous_fst⟩

abbrev PolarDomain (p m : ℕ) := positiveRadii × (RoundSphere p × GroupCoordinates m)

abbrev polarModel (p m : ℕ) :=
  (𝓘(ℝ, ℝ)).prod ((𝓡 p).prod 𝓘(ℝ, GroupCoordinates m))

/-- Only the coordinate representation changes; this is the canonical `WithLp`
continuous linear equivalence, not a change to the round sphere. -/
def spatialCoordinates (p : ℕ) : AngularAmbient p ≃L[ℝ] (Fin (p + 1) → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (p + 1) => ℝ)

def euclideanFirst {p m : ℕ} (q : nonaxis p m) : AngularAmbient p :=
  (spatialCoordinates p).symm q.1.1

theorem euclideanFirst_ne_zero {p m : ℕ} (q : nonaxis p m) : euclideanFirst q ≠ 0 := by
  intro hz
  apply q.property
  have he := congrArg (spatialCoordinates p) hz
  simpa [euclideanFirst] using he

theorem unitSphere_norm {p : ℕ} (u : RoundSphere p) : ‖(u : AngularAmbient p)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

theorem unitSphere_ne_zero {p : ℕ} (u : RoundSphere p) : (u : AngularAmbient p) ≠ 0 := by
  intro hz
  have h := unitSphere_norm u
  simp [hz] at h

def polarChartToCartesian {p m : ℕ} (a : PolarDomain p m) : nonaxis p m :=
  ⟨((a.1 : ℝ) • spatialCoordinates p (a.2.1 : AngularAmbient p), a.2.2), by
    apply smul_ne_zero a.1.property.ne'
    intro hz
    apply unitSphere_ne_zero a.2.1
    exact (spatialCoordinates p).injective (by simpa using hz)⟩

def polarChartFromCartesian {p m : ℕ} (q : nonaxis p m) : PolarDomain p m :=
  (⟨‖euclideanFirst q‖, norm_pos_iff.mpr (euclideanFirst_ne_zero q)⟩,
    (⟨‖euclideanFirst q‖⁻¹ • euclideanFirst q, by
      simp only [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (euclideanFirst_ne_zero q))⟩,
    q.1.2))

theorem polarChart_right_inverse {p m : ℕ} (q : nonaxis p m) :
    polarChartToCartesian (polarChartFromCartesian q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · change ‖euclideanFirst q‖ •
      spatialCoordinates p (‖euclideanFirst q‖⁻¹ • euclideanFirst q) = q.1.1
    rw [map_smul, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (euclideanFirst_ne_zero q)), one_smul]
    exact (spatialCoordinates p).apply_symm_apply _
  · rfl

theorem polarChart_left_inverse {p m : ℕ} (a : PolarDomain p m) :
    polarChartFromCartesian (polarChartToCartesian a) = a := by
  rcases a with ⟨⟨r, hr⟩, u, h⟩
  have he : euclideanFirst (polarChartToCartesian (⟨r, hr⟩, u, h)) =
      r • (u : AngularAmbient p) := by
    simp [euclideanFirst, polarChartToCartesian]
  have hn : ‖euclideanFirst (polarChartToCartesian (⟨r, hr⟩, u, h))‖ = r := by
    rw [he, norm_smul, Real.norm_of_nonneg hr.le, unitSphere_norm, mul_one]
  apply Prod.ext
  · apply Subtype.ext
    exact hn
  · apply Prod.ext
    · apply Subtype.ext
      change ‖euclideanFirst (polarChartToCartesian (⟨r, hr⟩, u, h))‖⁻¹ •
        euclideanFirst (polarChartToCartesian (⟨r, hr⟩, u, h)) = (u : AngularAmbient p)
      rw [hn, he, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    · rfl

theorem polarChartToCartesian_contMDiff (p m : ℕ) :
    ContMDiff (polarModel p m) 𝓘(ℝ, Space p m) ∞ (@polarChartToCartesian p m) := by
  have hR : ContMDiff (polarModel p m) 𝓘(ℝ, ℝ) ∞
      (fun a : PolarDomain p m => (a.1 : ℝ)) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have hU : ContMDiff (polarModel p m) 𝓘(ℝ, Fin (p + 1) → ℝ) ∞
      (fun a : PolarDomain p m => spatialCoordinates p (a.2.1 : AngularAmbient p)) :=
    (spatialCoordinates p).contDiff.contMDiff.comp
      (contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_snd))
  have hH : ContMDiff (polarModel p m) 𝓘(ℝ, GroupCoordinates m) ∞
      (fun a : PolarDomain p m => a.2.2) := contMDiff_snd.comp contMDiff_snd
  exact (ContMDiff.subtypeVal_comp_iff (nonaxis p m) _).mp
    ((hR.smul hU).prodMk_space hH)

theorem euclideanFirst_contMDiff (p m : ℕ) :
    ContMDiff 𝓘(ℝ, Space p m) 𝓘(ℝ, AngularAmbient p) ∞ (@euclideanFirst p m) := by
  have h := (((spatialCoordinates p).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Fin (p + 1) → ℝ) (GroupCoordinates m))).contMDiff
      (n := ∞)).comp
      (contMDiff_subtype_val (I := 𝓘(ℝ, Space p m)) (U := nonaxis p m))
  convert! h using 1

theorem euclideanFirst_norm_contMDiff (p m : ℕ) :
    ContMDiff 𝓘(ℝ, Space p m) 𝓘(ℝ, ℝ) ∞
      (fun q : nonaxis p m => ‖euclideanFirst q‖) := by
  intro q
  exact (contDiffAt_norm ℝ (euclideanFirst_ne_zero q)).contMDiffAt.comp q
    (euclideanFirst_contMDiff p m q)

theorem polarChartFromCartesian_contMDiff (p m : ℕ) :
    ContMDiff 𝓘(ℝ, Space p m) (polarModel p m) ∞ (@polarChartFromCartesian p m) := by
  have hN := euclideanFirst_norm_contMDiff p m
  have hR : ContMDiff 𝓘(ℝ, Space p m) 𝓘(ℝ, ℝ) ∞
      (fun q : nonaxis p m => (polarChartFromCartesian q).1) :=
    (ContMDiff.subtypeVal_comp_iff positiveRadii _).mp hN
  have hU0 : ContMDiff 𝓘(ℝ, Space p m) 𝓘(ℝ, AngularAmbient p) ∞
      (fun q : nonaxis p m => ‖euclideanFirst q‖⁻¹ • euclideanFirst q) :=
    (hN.inv₀ (fun q => norm_ne_zero_iff.mpr (euclideanFirst_ne_zero q))).smul
      (euclideanFirst_contMDiff p m)
  have hU : ContMDiff 𝓘(ℝ, Space p m) (𝓡 p) ∞
      (fun q : nonaxis p m => (polarChartFromCartesian q).2.1) :=
    hU0.codRestrict_sphere (fun q => (polarChartFromCartesian q).2.1.property)
  have hH : ContMDiff 𝓘(ℝ, Space p m) 𝓘(ℝ, GroupCoordinates m) ∞
      (fun q : nonaxis p m => q.1.2) := by
    have h := ((ContinuousLinearMap.snd ℝ (Fin (p + 1) → ℝ) (GroupCoordinates m)).contMDiff
      (n := ∞)).comp (contMDiff_subtype_val (I := 𝓘(ℝ, Space p m)) (U := nonaxis p m))
    convert! h using 1
  exact hR.prodMk (hU.prodMk hH)

/-- A genuine smooth diffeomorphism from positive radius times the standard
unit sphere times the Heisenberg coordinate space onto the Cartesian nonaxis. -/
def polarDiffeomorph (p m : ℕ) :
    Diffeomorph (polarModel p m) 𝓘(ℝ, Space p m) (PolarDomain p m) (nonaxis p m) ∞ where
  toFun := polarChartToCartesian
  invFun := polarChartFromCartesian
  left_inv := polarChart_left_inverse
  right_inv := polarChart_right_inverse
  contMDiff_toFun := polarChartToCartesian_contMDiff p m
  contMDiff_invFun := polarChartFromCartesian_contMDiff p m

/-- The actual manifold differential of the standard sphere inclusion. -/
def sphereInclusionTangent {p : ℕ} (u : RoundSphere p) :
    TangentSpace (𝓡 p) u →L[ℝ] AngularAmbient p :=
  mvfderiv (𝓡 p) (Subtype.val : RoundSphere p → AngularAmbient p) u

local instance sphereTangentNormable (p : ℕ) (u : RoundSphere p) :
    IsNormableSpace ℝ (TangentSpace (𝓡 p) u) :=
  instIsNormableSpaceTangentSpace (𝓡 p) u

/-- The standard induced round bilinear form on the genuine sphere tangent space. -/
def roundBilinearForm {p : ℕ} (u : RoundSphere p) :
    TangentSpace (𝓡 p) u →L[ℝ] TangentSpace (𝓡 p) u →L[ℝ] ℝ :=
  (innerSL ℝ : AngularAmbient p →L[ℝ] AngularAmbient p →L[ℝ] ℝ).bilinearComp
    (sphereInclusionTangent u) (sphereInclusionTangent u)

def sphereTangentCoordinates {p : ℕ} (u : RoundSphere p)
    (v : TangentSpace (𝓡 p) u) : Fin (p + 1) → ℝ :=
  spatialCoordinates p (sphereInclusionTangent u v)

theorem roundBilinearForm_symmetric {p : ℕ} (u : RoundSphere p)
    (v w : TangentSpace (𝓡 p) u) :
    roundBilinearForm u v w = roundBilinearForm u w v := by
  change inner ℝ (sphereInclusionTangent u v) (sphereInclusionTangent u w) =
    inner ℝ (sphereInclusionTangent u w) (sphereInclusionTangent u v)
  exact real_inner_comm _ _

theorem roundBilinearForm_positive {p : ℕ} (u : RoundSphere p)
    (v : TangentSpace (𝓡 p) u) (hv : v ≠ 0) : 0 < roundBilinearForm u v v := by
  change 0 < inner ℝ (sphereInclusionTangent u v) (sphereInclusionTangent u v)
  apply real_inner_self_pos.mpr
  intro hz
  apply hv
  apply injective_mvfderiv_subtypeVal_sphere (n := p) u
  simpa [sphereInclusionTangent] using hz

theorem unitSphere_coordinates_unit {p : ℕ} (u : RoundSphere p) :
    (∑ i, (spatialCoordinates p (u : AngularAmbient p) i) ^ 2) = 1 := by
  have h := u.property
  change (u : AngularAmbient p) ∈ Metric.sphere (0 : AngularAmbient p) 1 at h
  rw [EuclideanSpace.sphere_zero_eq 1 (by norm_num)] at h
  simpa [spatialCoordinates] using h

theorem sphereTangentCoordinates_orthogonal {p : ℕ} (u : RoundSphere p)
    (v : TangentSpace (𝓡 p) u) :
    (∑ i, spatialCoordinates p (u : AngularAmbient p) i * sphereTangentCoordinates u v i) = 0 := by
  have hmem : sphereInclusionTangent u v ∈ (ℝ ∙ (u : AngularAmbient p))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := p) u]
    exact ⟨v, rfl⟩
  have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
  simpa [PiLp.inner_apply, spatialCoordinates, sphereTangentCoordinates, mul_comm] using hi

theorem roundBilinearForm_eq_sum {p : ℕ} (u : RoundSphere p)
    (v w : TangentSpace (𝓡 p) u) :
    roundBilinearForm u v w =
      ∑ i, sphereTangentCoordinates u v i * sphereTangentCoordinates u w i := by
  change inner ℝ (sphereInclusionTangent u v) (sphereInclusionTangent u w) = _
  simp [PiLp.inner_apply, spatialCoordinates, sphereTangentCoordinates, mul_comm]

/-- The exact paper metric pairing for genuine standard-sphere tangent vectors.
Orthogonality is derived from the actual differential of the sphere inclusion,
rather than imposed as a replacement definition of the tangent space. -/
theorem polar_metric_on_sphere_tangents {p m : ℕ} {r : ℝ} (hr : 0 < r)
    (u : RoundSphere p) (h a b : GroupCoordinates m)
    (v w : TangentSpace (𝓡 p) u) (t s : ℝ) :
    metricTensor (polarMap (r, (spatialCoordinates p (u : AngularAmbient p), h)))
      (fderiv ℝ polarMap (r, (spatialCoordinates p (u : AngularAmbient p), h))
        (t, (sphereTangentCoordinates u v, a)))
      (fderiv ℝ polarMap (r, (spatialCoordinates p (u : AngularAmbient p), h))
        (s, (sphereTangentCoordinates u w, b))) =
      t * s + (paperF r) ^ 2 * roundBilinearForm u v w +
      (paperA r) ^ 2 * ((∑ i, a.1 i * b.1 i) + ∑ i, a.2.1 i * b.2.1 i) +
      (paperB r) ^ 2 *
        ((a.2.2 - ∑ i, h.1 i * a.2.1 i) * (b.2.2 - ∑ i, h.1 i * b.2.1 i)) := by
  rw [roundBilinearForm_eq_sum]
  exact polar_metric_pullback hr (spatialCoordinates p (u : AngularAmbient p), h)
    (sphereTangentCoordinates u v, a) (sphereTangentCoordinates u w, b) t s
    (unitSphere_coordinates_unit u) (sphereTangentCoordinates_orthogonal u v)
    (sphereTangentCoordinates_orthogonal u w)

def polarRadius {p m : ℕ} (a : PolarDomain p m) : ℝ := a.1
abbrev polarAngular {p m : ℕ} (a : PolarDomain p m) : RoundSphere p := a.2.1
def polarGroup {p m : ℕ} (a : PolarDomain p m) : GroupCoordinates m := a.2.2
def polarAngularCoordinates {p m : ℕ} (a : PolarDomain p m) : Fin (p + 1) → ℝ :=
  spatialCoordinates p (a.2.1 : AngularAmbient p)
def polarAmbientMap {p m : ℕ} (a : PolarDomain p m) : Space p m :=
  (polarChartToCartesian a).val

theorem polarRadius_contMDiff (p m : ℕ) :
    ContMDiff (polarModel p m) 𝓘(ℝ, ℝ) ∞ (@polarRadius p m) :=
  contMDiff_subtype_val.comp contMDiff_fst

theorem polarAngular_contMDiff (p m : ℕ) :
    ContMDiff (polarModel p m) (𝓡 p) ∞ (@polarAngular p m) :=
  contMDiff_fst.comp contMDiff_snd

theorem polarGroup_contMDiff (p m : ℕ) :
    ContMDiff (polarModel p m) 𝓘(ℝ, GroupCoordinates m) ∞ (@polarGroup p m) :=
  contMDiff_snd.comp contMDiff_snd

theorem polarAngularCoordinates_contMDiff (p m : ℕ) :
    ContMDiff (polarModel p m) 𝓘(ℝ, Fin (p + 1) → ℝ) ∞ (@polarAngularCoordinates p m) :=
  (spatialCoordinates p).contDiff.contMDiff.comp
    (contMDiff_coe_sphere.comp (polarAngular_contMDiff p m))

theorem polarAmbientMap_contMDiff (p m : ℕ) :
    ContMDiff (polarModel p m) 𝓘(ℝ, Space p m) ∞ (@polarAmbientMap p m) :=
  contMDiff_subtype_val.comp (polarChartToCartesian_contMDiff p m)

private theorem mvfderiv_pair_apply {p m : ℕ}
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : PolarDomain p m → F} {g : PolarDomain p m → G} {a : PolarDomain p m}
    (hf : MDifferentiableAt (polarModel p m) 𝓘(ℝ, F) f a)
    (hg : MDifferentiableAt (polarModel p m) 𝓘(ℝ, G) g a)
    (v : TangentSpace (polarModel p m) a) :
    mvfderiv (polarModel p m) (fun x => (f x, g x)) a v =
      (mvfderiv (polarModel p m) f a v, mvfderiv (polarModel p m) g a v) := by
  change mfderiv (polarModel p m) 𝓘(ℝ, F × G) (fun x => (f x, g x)) a v =
    (mfderiv (polarModel p m) 𝓘(ℝ, F) f a v,
      mfderiv (polarModel p m) 𝓘(ℝ, G) g a v)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMk hf hg]
  rfl

private theorem mvfderiv_linear_comp_apply {p m : ℕ}
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : PolarDomain p m → F} {a : PolarDomain p m}
    (hf : MDifferentiableAt (polarModel p m) 𝓘(ℝ, F) f a)
    (v : TangentSpace (polarModel p m) a) :
    mvfderiv (polarModel p m) (L ∘ f) a v = L (mvfderiv (polarModel p m) f a v) := by
  rw [mvfderiv_comp_apply a ((L.contMDiff (n := 1)).mdifferentiableAt one_ne_zero) hf,
    mvfderiv_eq_fderiv, L.fderiv]
  rfl

theorem polarAngularCoordinates_mvfderiv {p m : ℕ} (a : PolarDomain p m)
    (v : TangentSpace (polarModel p m) a) :
    mvfderiv (polarModel p m) polarAngularCoordinates a v =
      sphereTangentCoordinates a.2.1
        (mfderiv (polarModel p m) (𝓡 p) polarAngular a v) := by
  have hU : MDifferentiableAt (𝓡 p) 𝓘(ℝ, AngularAmbient p)
      (Subtype.val : RoundSphere p → AngularAmbient p) a.2.1 :=
    (contMDiff_coe_sphere (n := p) (m := 1)).mdifferentiableAt one_ne_zero
  have hA := (polarAngular_contMDiff p m).mdifferentiableAt (x := a) (by simp)
  change mvfderiv (polarModel p m)
    ((spatialCoordinates p).toContinuousLinearMap ∘
      (Subtype.val ∘ (@polarAngular p m))) a v = _
  rw [mvfderiv_linear_comp_apply _ (hU.comp a hA) v,
    mvfderiv_comp_apply a hU hA]
  rfl

set_option maxHeartbeats 1000000 in
/-- The derivative of the actual manifold chart, with its sphere component read
through the actual differential of the canonical sphere inclusion. -/
theorem polarAmbientMap_mvfderiv {p m : ℕ} (a : PolarDomain p m)
    (v : TangentSpace (polarModel p m) a) :
    mvfderiv (polarModel p m) polarAmbientMap a v =
      polarDerivative (polarRadius a)
        (spatialCoordinates p (a.2.1 : AngularAmbient p), a.2.2)
        (mvfderiv (polarModel p m) polarRadius a v,
          (sphereTangentCoordinates a.2.1
            (mfderiv (polarModel p m) (𝓡 p) polarAngular a v),
           mvfderiv (polarModel p m) polarGroup a v)) := by
  have hR := (polarRadius_contMDiff p m).mdifferentiableAt (x := a) (by simp)
  have hU := (polarAngularCoordinates_contMDiff p m).mdifferentiableAt (x := a) (by simp)
  have hH := (polarGroup_contMDiff p m).mdifferentiableAt (x := a) (by simp)
  change mvfderiv (polarModel p m)
    (fun x : PolarDomain p m =>
      (((@polarRadius p m) • (@polarAngularCoordinates p m)) x, polarGroup x)) a v = _
  have hp := mvfderiv_pair_apply (hR.smul hU) hH v
  have hs := congrArg (fun L => L v) (mvfderiv_smul hR hU)
  calc
    _ = (mvfderiv (polarModel p m) ((@polarRadius p m) • (@polarAngularCoordinates p m)) a v,
        mvfderiv (polarModel p m) polarGroup a v) := hp
    _ = (polarRadius a • mvfderiv (polarModel p m) polarAngularCoordinates a v +
        mvfderiv (polarModel p m) polarRadius a v • polarAngularCoordinates a,
        mvfderiv (polarModel p m) polarGroup a v) := by
      apply congrArg (fun z => (z, mvfderiv (polarModel p m) polarGroup a v))
      simpa only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply] using hs
    _ = _ := by
      rw [polarAngularCoordinates_mvfderiv]
      rfl

/-- The pullback pairing through the actual manifold differential of the genuine
polar chart.  The angular term is the standard induced round pairing on `S^p`.
This identity is the metric-identification input for a warped-product constructor. -/
theorem polarAmbientMap_metric_pairing {p m : ℕ} (a : PolarDomain p m)
    (v w : TangentSpace (polarModel p m) a) :
    metricTensor (polarAmbientMap a)
      (mvfderiv (polarModel p m) polarAmbientMap a v)
      (mvfderiv (polarModel p m) polarAmbientMap a w) =
      mvfderiv (polarModel p m) polarRadius a v *
        mvfderiv (polarModel p m) polarRadius a w +
      (paperF (polarRadius a)) ^ 2 * roundBilinearForm a.2.1
        (mfderiv (polarModel p m) (𝓡 p) polarAngular a v)
        (mfderiv (polarModel p m) (𝓡 p) polarAngular a w) +
      (paperA (polarRadius a)) ^ 2 *
        ((∑ i, (mvfderiv (polarModel p m) polarGroup a v).1 i *
          (mvfderiv (polarModel p m) polarGroup a w).1 i) +
         ∑ i, (mvfderiv (polarModel p m) polarGroup a v).2.1 i *
          (mvfderiv (polarModel p m) polarGroup a w).2.1 i) +
      (paperB (polarRadius a)) ^ 2 *
        (((mvfderiv (polarModel p m) polarGroup a v).2.2 -
            ∑ i, a.2.2.1 i * (mvfderiv (polarModel p m) polarGroup a v).2.1 i) *
         ((mvfderiv (polarModel p m) polarGroup a w).2.2 -
            ∑ i, a.2.2.1 i * (mvfderiv (polarModel p m) polarGroup a w).2.1 i)) := by
  rw [polarAmbientMap_mvfderiv, polarAmbientMap_mvfderiv]
  simpa only [polarMap_fderiv, polarAmbientMap, polarChartToCartesian, polarRadius, polarMap] using
    (polar_metric_on_sphere_tangents a.1.property a.2.1 a.2.2
      (mvfderiv (polarModel p m) polarGroup a v)
      (mvfderiv (polarModel p m) polarGroup a w)
      (mfderiv (polarModel p m) (𝓡 p) polarAngular a v)
      (mfderiv (polarModel p m) (𝓡 p) polarAngular a w)
      (mvfderiv (polarModel p m) polarRadius a v)
      (mvfderiv (polarModel p m) polarRadius a w))

/-- The radial-Heisenberg factor, before taking its product with the round sphere. -/
abbrev WarpedBase (m : ℕ) := positiveRadii × GroupCoordinates m
abbrev warpedBaseModel (m : ℕ) := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, GroupCoordinates m)
abbrev WarpedPolarDomain (p m : ℕ) := WarpedBase m × RoundSphere p
abbrev warpedPolarModel (p m : ℕ) := (warpedBaseModel m).prod (𝓡 p)

/-- Reordering the actual smooth product puts the radial-Heisenberg base first
and the canonical round sphere second, as in a warped product. -/
def warpedPolarReorder (p m : ℕ) :
    Diffeomorph (warpedPolarModel p m) (polarModel p m)
      (WarpedPolarDomain p m) (PolarDomain p m) ∞ where
  toFun a := (a.1.1, a.2, a.1.2)
  invFun a := ((a.1, a.2.2), a.2.1)
  left_inv := by rintro ⟨⟨r, h⟩, u⟩; rfl
  right_inv := by rintro ⟨r, u, h⟩; rfl
  contMDiff_toFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))
  contMDiff_invFun :=
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)).prodMk
      (contMDiff_fst.comp contMDiff_snd)

/-- The genuine polar diffeomorphism in base-times-round-sphere order. -/
def warpedPolarDiffeomorph (p m : ℕ) :
    Diffeomorph (warpedPolarModel p m) 𝓘(ℝ, Space p m)
      (WarpedPolarDomain p m) (nonaxis p m) ∞ :=
  (warpedPolarReorder p m).trans (polarDiffeomorph p m)

#print axioms polarDiffeomorph
#print axioms roundBilinearForm_positive
#print axioms polar_metric_on_sphere_tangents
#print axioms polarAmbientMap_mvfderiv
#print axioms polarAmbientMap_metric_pairing
#print axioms warpedPolarDiffeomorph

end

end RicciVerification.Cartesian
