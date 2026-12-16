module

public import RicciVerification.L1DiscretePlanarPacking
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual planar approximation on every FIXED wide window at the SAME test scale.

Author: source_inventory Codex AI, exclusively authorized to author this new
leaf and excluded from independent body review. Earlier participation includes
source affine/LEFT translations, compactness/classification, characteristic
and polygon/NY research, and separate source reviews. Initial draft authoring
is source-only. Any later authorized focused native check is separately
receipted for THIS changed leaf with cached imports; no successful run,
ancestor rebuild, whole-closure audit or Comparator result is asserted here.

The proof pattern adapts the separately credited lean_reuse_review
HeisenbergDiscretePlanarApproximation, whose accepted implementation is not
edited. The varying-global-cut compactness and prefix argument retain
mathematical_review's HeisenbergFiniteChargeApproximation provenance.
The fixed limiting halfspace is sampled using that author's separately
credited HeisenbergHalfspaceTileSampling, including the real floor/shear,
actual coefficient conversion and arbitrary fixed-coordinate-box L1 theorem.
Primary's actual checked H5 classifier and constant-model assembly discharge
classification internally: NO model-classification hypothesis remains.

For q in integerBox(H*r), r>=1, a TRUE normalized fine tile is
delta_(1/r)(realify(q)*u) with u in the actual unit box. Its horizontal
absolute coordinates are <=H+1/r<=H+1. Its RAW central coordinate has
absolute value <=H^2+2H/r+1/r^2<=(H+1)^2, including the two actual q.x*u.y
shear terms. Thus the whole tile lies in coordinateBox(H+1), for ALL natural
H including zero and every signed q. No ideal/coarse-cell identity is used.

The finite-region-lift integral is exactly disagreement-cardinality/r^6.
Comparison to an UNCLIPPED sample on the fixed collar, followed by sampling
of ONE fixed limiting halfspace, supplies the actual discrete approximation.
The contradiction uses arbitrary VARYING global cuts and their original
common-B regularity, capacities and whole-cut prefix charges. No uniform
sampling rate in the halfspace functional/level is assumed.

The final n depends on B,H,epsilon and precedes ALL global cuts, centers and
base radii r. The model is clipped only to a*integerBox(H*r); its coefficients
use the actual additive-constant symmetricAffineValue convention. Tests stay
at the SAME base r, with original horizon (n+1)*r. The 14R form retains only
the explicit (n+1)*r<=14R guard and never rescales the test base/net spacing.
This supplies no coherent stopping region, bad-profile preservation,
small-boundary/Carleson construction or full NY endpoint.

Owned actual tiles, finite region lifts, translations, sampling, classification
and regularity retain their original recorded author/primary-fix provenance.
Canonical set-integral/indicator, finite-sum/cardinality, pointwise finite-set
action and ordered-field APIs retain the pinned Lean/Mathlib Apache 2.0
notices and original contributors, including Zhouhang Zhou, Yury Kudryashov,
Remy Degenne, Floris van Doorn and Yael Dillies. No canonical implementation
is copied or modified, and no raw-point metric/measure instance is installed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology Pointwise symmDiff BigOperators
namespace RicciVerification.HeisenbergWideDiscretePlanarApproximation
noncomputable section
open RicciVerification.Lattice L1Perimeter HeisenbergCoordinateMeasure
open HeisenbergCoordinateDilation HeisenbergUnitTiles HeisenbergUnitTileMeasure
open HeisenbergTileLift HeisenbergScaledTileLift HeisenbergFiniteRegionLift
open HeisenbergCoordinateBoxes HeisenbergCoordinateBoxApproximation
open HeisenbergTileRightAction HeisenbergHalfspaceTileSampling
open HeisenbergFiniteChargeApproximation HeisenbergZeroDefectClassification
open HeisenbergDiscretePlanarApproximation L1DiscretePlanarPacking
attribute [local instance] Classical.propDecidable

def WidePlanarApproximationAt (H : ℕ) (epsilon : ℝ) (A : Finset (Point 2))
    (a : Point 2) (r : ℕ) : Prop :=
  ∃(alpha beta : Fin 2 → ℝ)(gamma d : ℝ),
    (((A∆symmetricPlanarBoxCut alpha beta gamma d a (H*r))∩
      (a • integerBox 2 (H*r))).card : ℝ) < epsilon*(r : ℝ)^6

/-- The collar is H+1, not a change of the base/test scale r. -/
theorem scaledUnitTile_subset_wide_collar (H : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (q : Point 2) (hq : q∈integerBox 2 (H*r)) :
    scaledUnitTile (r : ℝ) q ⊆ coordinateBox 2 (H+1) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrp : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hqb := (mem_integerBox q).mp hq
  have hqx (j : Fin 2) : |(q.x j : ℝ)| ≤ (H : ℝ)*(r : ℝ) := by
    exact_mod_cast hqb.1 j
  have hqy (j : Fin 2) : |(q.y j : ℝ)| ≤ (H : ℝ)*(r : ℝ) := by
    exact_mod_cast hqb.2.1 j
  have hqz : |(q.z : ℝ)| ≤ (H : ℝ)^2*(r : ℝ)^2 := by
    have h : |(q.z : ℝ)| ≤ (((H*r : ℕ) : ℝ))^2 := by exact_mod_cast hqb.2.2
    simpa only [Nat.cast_mul,mul_pow] using h
  rintro x ⟨y,hy,rfl⟩
  rw [coordinateUnitTile_eq_left_image] at hy
  obtain ⟨u,hu,rfl⟩ := hy
  have hub := (mem_coordinateUnitBox u).mp hu
  have hux (j : Fin 2) : |u.1.1 j| ≤ 1 := by
    rw [abs_of_nonneg (hub.1 j).1]
    exact (hub.1 j).2.le
  have huy (j : Fin 2) : |u.1.2 j| ≤ 1 := by
    rw [abs_of_nonneg (hub.2.1 j).1]
    exact (hub.2.1 j).2.le
  have huz : |u.2| ≤ 1 := by
    rw [abs_of_nonneg hub.2.2.1]
    exact hub.2.2.2.le
  have hprod (j : Fin 2) : |(q.x j : ℝ)*u.1.2 j| ≤ (H : ℝ)*(r : ℝ) := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul (hqx j) (huy j) (abs_nonneg _) (by positivity : (0 : ℝ) ≤ (H : ℝ)*(r : ℝ))
  have hrr : (r : ℝ) ≤ (r : ℝ)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr hrR)]
  apply (mem_coordinateBox _).mpr
  refine ⟨?_,?_,?_⟩
  · intro j
    change |(r : ℝ)⁻¹*((q.x j : ℝ)+u.1.1 j)| ≤ ((H+1 : ℕ) : ℝ)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hrp)]
    have hs : |(q.x j : ℝ)+u.1.1 j| ≤ ((H : ℝ)+1)*(r : ℝ) := by
      have ht := abs_add_le (q.x j : ℝ) (u.1.1 j)
      nlinarith only [ht,hqx j,hux j,hrR]
    calc
      _ ≤ (r : ℝ)⁻¹*(((H : ℝ)+1)*(r : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hrp.le)
      _ = (H : ℝ)+1 := by field_simp [hrp.ne'] <;> ring
      _ = _ := by norm_num
  · intro j
    change |(r : ℝ)⁻¹*((q.y j : ℝ)+u.1.2 j)| ≤ ((H+1 : ℕ) : ℝ)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hrp)]
    have hs : |(q.y j : ℝ)+u.1.2 j| ≤ ((H : ℝ)+1)*(r : ℝ) := by
      have ht := abs_add_le (q.y j : ℝ) (u.1.2 j)
      nlinarith only [ht,hqy j,huy j,hrR]
    calc
      _ ≤ (r : ℝ)⁻¹*(((H : ℝ)+1)*(r : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hrp.le)
      _ = (H : ℝ)+1 := by field_simp [hrp.ne'] <;> ring
      _ = _ := by norm_num
  · change |((r : ℝ)⁻¹)^2*
        ((q.z : ℝ)+u.2+∑j : Fin 2,(q.x j : ℝ)*u.1.2 j)| ≤ (((H+1 : ℕ) : ℝ))^2
    rw [Fin.sum_univ_two,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hs : |(q.z : ℝ)+u.2+
        ((q.x 0 : ℝ)*u.1.2 0+(q.x 1 : ℝ)*u.1.2 1)| ≤
        ((H : ℝ)+1)^2*(r : ℝ)^2 := by
      have h1 := abs_add_le ((q.z : ℝ)+u.2)
        ((q.x 0 : ℝ)*u.1.2 0+(q.x 1 : ℝ)*u.1.2 1)
      have h2 := abs_add_le (q.z : ℝ) u.2
      have h3 := abs_add_le ((q.x 0 : ℝ)*u.1.2 0) ((q.x 1 : ℝ)*u.1.2 1)
      have hHrr := mul_le_mul_of_nonneg_left hrr (by positivity : 0 ≤ 2*(H : ℝ))
      have hrSq : (1 : ℝ) ≤ (r : ℝ)^2 := by nlinarith only [hrR,hrr]
      nlinarith only [h1,h2,h3,hqz,huz,hprod 0,hprod 1,hHrr,hrSq]
    calc
      _ ≤ ((r : ℝ)⁻¹)^2*(((H : ℝ)+1)^2*(r : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = ((H : ℝ)+1)^2 := by field_simp [hrp.ne'] <;> ring
      _ = _ := by norm_num

theorem wide_tileIndex_mem_box_implies_mem_collar (H : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (x : CoordinateSpace 2) (hx : scaledTileIndex (r : ℝ) x∈integerBox 2 (H*r)) :
    x∈coordinateBox 2 (H+1) := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  apply scaledUnitTile_subset_wide_collar H hr (scaledTileIndex (r : ℝ) x) hx
  exact (mem_scaledUnitTile_iff hrp _ x).mpr rfl

/-- Exact finite mass against an UNCLIPPED sample on the fixed H+1 collar. -/
theorem wide_normalized_disagreement_le_sample_error (H : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (A P : Finset (Point 2)) (sample : CoordinateSpace 2 → ℝ)
    (hsample : IntegrableOn sample (coordinateBox 2 (H+1))
      (volume : Measure (CoordinateSpace 2)))
    (hmatch : ∀x : CoordinateSpace 2,
      scaledTileIndex (r : ℝ) x∈integerBox 2 (H*r) →
        scaledCutFunction (r : ℝ) P x=sample x) :
    ((((A∆P)∩integerBox 2 (H*r)).card : ℝ)/(r : ℝ)^6) ≤
      ∫x in coordinateBox 2 (H+1),‖scaledCutFunction (r : ℝ) A x-sample x‖ ∂volume := by
  have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let D := integerBox 2 (H*r)
  let F : Point 2 → ℝ := fun q => cutIndicator A q-cutIndicator P q
  let u : CoordinateSpace 2 → ℝ := scaledRegionLift (r : ℝ) D F
  let g : CoordinateSpace 2 → ℝ := fun x => ‖scaledCutFunction (r : ℝ) A x-sample x‖
  have hi : Integrable (fun x : CoordinateSpace 2 => ‖u x‖)
      (volume : Measure (CoordinateSpace 2)) :=
    integrable_norm_scaledRegionLift hrp D F
  have hg : IntegrableOn g (coordinateBox 2 (H+1))
      (volume : Measure (CoordinateSpace 2)) :=
    ((integrable_scaledCutFunction hrp A).integrableOn.sub hsample).norm
  have hgi : Integrable ((coordinateBox 2 (H+1)).indicator g)
      (volume : Measure (CoordinateSpace 2)) :=
    (integrable_indicator_iff (measurableSet_coordinateBox 2 (H+1))).mpr hg
  have hpoint (x : CoordinateSpace 2) : ‖u x‖ ≤ (coordinateBox 2 (H+1)).indicator g x := by
    by_cases hx : scaledTileIndex (r : ℝ) x∈D
    · have hxc := wide_tileIndex_mem_box_implies_mem_collar H hr x hx
      rw [Set.indicator_of_mem hxc]
      have he : u x=scaledCutFunction (r : ℝ) A x-sample x := by
        have hb := hmatch x hx
        rw [scaledCutFunction_apply] at hb
        change cutIndicator P (scaledTileIndex (r : ℝ) x)=sample x at hb
        change (if scaledTileIndex (r : ℝ) x∈D then
          cutIndicator A (scaledTileIndex (r : ℝ) x)-
            cutIndicator P (scaledTileIndex (r : ℝ) x) else 0)=_
        rw [if_pos hx,hb]
        rfl
      simpa only [he,g] using le_refl ‖scaledCutFunction (r : ℝ) A x-sample x‖
    · have he : u x=0 := by
        change (if scaledTileIndex (r : ℝ) x∈D then F _ else 0)=0
        rw [if_neg hx]
      rw [he,norm_zero]
      by_cases hxc : x∈coordinateBox 2 (H+1)
      · rw [Set.indicator_of_mem hxc]
        exact norm_nonneg _
      · simpa only [Set.indicator_of_notMem hxc] using le_refl (0 : ℝ)
  have hmass : (∫x : CoordinateSpace 2,‖u x‖ ∂volume)=
      ((((A∆P)∩integerBox 2 (H*r)).card : ℝ)/(r : ℝ)^6) := by
    change (∫x : CoordinateSpace 2,
      ‖scaledRegionLift (r : ℝ) D (fun q => cutIndicator A q-cutIndicator P q) x‖ ∂volume)=_
    rw [integral_norm_scaledRegionLift hrp,cut_l1_on_eq_disagreement_card]
    change ((r : ℝ)^6)⁻¹*((((A∆P)∩integerBox 2 (H*r)).card : ℝ))=_
    rw [div_eq_mul_inv,mul_comm]
  have h := integral_mono hi hgi hpoint
  rw [hmass,integral_indicator (measurableSet_coordinateBox 2 (H+1))] at h
  exact h

theorem wide_normalized_disagreement_tendsto (H : ℕ)
    (A P : ℕ → Finset (Point 2)) (r : ℕ → ℕ) (hr : ∀j,1 ≤ r j)
    (S : Set (CoordinateSpace 2)) (hS : MeasurableSet S)
    (sample : ℕ → CoordinateSpace 2 → ℝ)
    (hsample : ∀j,IntegrableOn (sample j) (coordinateBox 2 (H+1))
      (volume : Measure (CoordinateSpace 2)))
    (hmatch : ∀j (x : CoordinateSpace 2),
      scaledTileIndex (r j : ℝ) x∈integerBox 2 (H*r j) →
        scaledCutFunction (r j : ℝ) (P j) x=sample j x)
    (hconv : Tendsto (fun j => localCutError (H+1) (r j : ℝ) (A j) S) atTop (𝓝 0))
    (hsampleConv : Tendsto
      (fun j => ∫x in coordinateBox 2 (H+1),
        ‖sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0)) :
    Tendsto (fun j => ((((A j∆P j)∩integerBox 2 (H*r j)).card : ℝ)/(r j : ℝ)^6))
      atTop (𝓝 0) := by
  have hSInt : IntegrableOn (S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
      (coordinateBox 2 (H+1)) (volume : Measure (CoordinateSpace 2)) :=
    (integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top 2 (H+1))).indicator hS
  have hbound (j : ℕ) :
      ((((A j∆P j)∩integerBox 2 (H*r j)).card : ℝ)/(r j : ℝ)^6) ≤
        localCutError (H+1) (r j : ℝ) (A j) S+
          ∫x in coordinateBox 2 (H+1),
            ‖sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume := by
    have hrp : (0 : ℝ) < (r j : ℝ) := by
      exact_mod_cast (show 0 < r j by have h:=hr j; omega)
    have hAInt : IntegrableOn (scaledCutFunction (r j : ℝ) (A j))
        (coordinateBox 2 (H+1)) (volume : Measure (CoordinateSpace 2)) :=
      (integrable_scaledCutFunction hrp (A j)).integrableOn
    have h1 : Integrable
        (fun x : CoordinateSpace 2 => ‖scaledCutFunction (r j : ℝ) (A j) x-
          S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖)
        (volume.restrict (coordinateBox 2 (H+1))) := (hAInt.sub hSInt).norm
    have h2 : Integrable
        (fun x : CoordinateSpace 2 => ‖sample j x-
          S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖)
        (volume.restrict (coordinateBox 2 (H+1))) := ((hsample j).sub hSInt).norm
    have htri : (∫x in coordinateBox 2 (H+1),
        ‖scaledCutFunction (r j : ℝ) (A j) x-sample j x‖ ∂volume) ≤
        ∫x in coordinateBox 2 (H+1),
          (‖scaledCutFunction (r j : ℝ) (A j) x-
              S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖+
            ‖sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖) ∂volume := by
      apply integral_mono (hAInt.sub (hsample j)).norm (h1.add h2)
      intro x
      change ‖scaledCutFunction (r j : ℝ) (A j) x-sample j x‖ ≤ _
      calc
        _=‖(scaledCutFunction (r j : ℝ) (A j) x-
            S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x)-
            (sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x)‖ := by
          congr 1
          ring
        _ ≤ _ := norm_sub_le _ _
    rw [integral_add h1 h2] at htri
    exact (wide_normalized_disagreement_le_sample_error H (hr j) (A j) (P j)
      (sample j) (hsample j) (hmatch j)).trans htri
  have ht := hconv.add hsampleConv
  have ht0 : Tendsto
      (fun j => localCutError (H+1) (r j : ℝ) (A j) S+
        ∫x in coordinateBox 2 (H+1),
          ‖sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 (0 : ℝ)) := by simpa only [zero_add] using ht
  exact squeeze_zero
    (fun j => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    hbound ht0

/-- ONE limiting halfspace functional is fixed before the sequence index. -/
theorem exists_wide_planar_sequence_of_local_model_limit (H : ℕ)
    (A : ℕ → Finset (Point 2)) (r : ℕ → ℕ) (hr : ∀j,1 ≤ r j)
    (hrTop : Tendsto r atTop atTop)
    (S : Set (CoordinateSpace 2)) (hS : S∈symmetricHalfspaceModels)
    (hconv : Tendsto (fun j => localCutError (H+1) (r j : ℝ) (A j) S) atTop (𝓝 0)) :
    ∃P : ℕ → Finset (Point 2),
      (∀j,∃(alpha beta : Fin 2 → ℝ)(gamma d : ℝ),
        P j=symmetricPlanarBoxCut alpha beta gamma d (1 : Point 2) (H*r j)) ∧
      Tendsto (fun j => ((((A j∆P j)∩integerBox 2 (H*r j)).card : ℝ)/(r j : ℝ)^6))
        atTop (𝓝 0) := by
  rcases hS with hEmpty | hFull | ⟨f,c,hf,hHalf⟩
  · subst S
    let P : ℕ → Finset (Point 2) := fun _ => ∅
    refine ⟨P,?_,?_⟩
    · intro j
      refine ⟨fun _ => 0,fun _ => 0,0,-1,?_⟩
      simp only [P,constant_symmetricPlanarBoxCut,
        show ¬((0 : ℝ)<(-1)) by norm_num,ite_false]
    · apply wide_normalized_disagreement_tendsto H A P r hr ∅ MeasurableSet.empty
        (fun _ _ => (0 : ℝ))
      · intro j
        exact integrableOn_const (C:=(0 : ℝ)) (coordinateBox_volume_ne_top 2 (H+1))
      · intro j x _hx
        simp only [P,scaledCutFunction_apply,cutIndicator,Finset.notMem_empty,if_false]
      · exact hconv
      · simpa only [Set.indicator_empty,Pi.zero_apply,sub_zero,norm_zero,integral_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · subst S
    let P : ℕ → Finset (Point 2) := fun j => integerBox 2 (H*r j)
    refine ⟨P,?_,?_⟩
    · intro j
      refine ⟨fun _ => 0,fun _ => 0,0,1,?_⟩
      simp only [P,constant_symmetricPlanarBoxCut,
        show (0 : ℝ)<1 by norm_num,ite_true,one_smul]
    · apply wide_normalized_disagreement_tendsto H A P r hr univ MeasurableSet.univ
        (fun _ _ => (1 : ℝ))
      · intro j
        exact integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top 2 (H+1))
      · intro j x hx
        rw [scaledCutFunction_apply]
        change cutIndicator (integerBox 2 (H*r j)) (scaledTileIndex (r j : ℝ) x)=1
        simp only [cutIndicator,if_pos hx]
      · exact hconv
      · simpa only [Set.indicator_univ,sub_self,norm_zero,integral_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · subst S
    let P : ℕ → Finset (Point 2) := fun j => finiteHalfcut (r j : ℝ) (H*r j) f c
    refine ⟨P,?_,?_⟩
    · intro j
      exact ⟨_,_,_,_,finiteHalfcut_eq_symmetricPlanarBoxCut (r j : ℝ) (H*r j) f c⟩
    · apply wide_normalized_disagreement_tendsto H A P r hr (symmetricHalfspace f c)
        (measurableSet_symmetricHalfspace f c)
        (fun j => sampledHalfspace (r j : ℝ) f c)
      · intro j
        exact sampledHalfspace_integrableOn_box (hr j) (H+1) f c
      · intro j x hx
        exact finiteHalfcut_lift_eq_sampled (r j : ℝ) (H*r j) f c x hx
      · exact hconv
      · exact sampledHalfspace_L1_tendsto r hr hrTop f hf c (H+1)

/-- Exact LEFT recentering on an arbitrary source window radius. -/
theorem wide_recentered_disagreement_card (A P : Finset (Point 2))
    (a : Point 2) (R : ℕ) :
    ((A∆(a • P))∩(a • integerBox 2 R)).card=
      (((a⁻¹ • A)∆P)∩integerBox 2 R).card := by
  have hA : a • (a⁻¹ • A)=A := by
    simp only [smul_smul,mul_inv_cancel,one_smul]
  calc
    _=(a • (((a⁻¹ • A)∆P)∩integerBox 2 R)).card := by
      rw [Finset.smul_finset_inter,Finset.smul_finset_symmDiff,hA]
    _=_ := Finset.card_smul_finset a _

/-- H and epsilon precede all global cuts; the classifier is internally paid. -/
theorem exists_uniform_finite_wide_planar_test_origin
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(r : ℕ),
      n+1 ≤ r → SourceRegularThrough A B ((n+1)*r) → PrefixChargeTests n A r →
        WidePlanarApproximationAt H epsilon A 1 r := by
  classical
  by_contra hfail
  have hchoices : ∀n : ℕ,∃(A : Finset (Point 2))(r : ℕ),
      n+1 ≤ r ∧ SourceRegularThrough A B ((n+1)*r) ∧
        PrefixChargeTests n A r ∧ ¬WidePlanarApproximationAt H epsilon A 1 r := by
    intro n
    by_contra hnone
    apply hfail
    refine ⟨n,?_⟩
    intro A r hr hreg htests
    by_contra hbad
    exact hnone ⟨A,r,hr,hreg,htests,hbad⟩
  choose A r hr hreg htests hbad using hchoices
  let N : ℕ → ℕ := fun j => (j+1)*r j
  have hrpos (j : ℕ) : 1 ≤ r j := by have hj:=hr j; omega
  have hshift : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have hrTop : Tendsto r atTop atTop := tendsto_atTop_mono hr hshift
  have hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j ≤ N j := by
    intro L
    filter_upwards [eventually_ge_atTop L] with j hj
    dsimp only [N]
    exact Nat.mul_le_mul_right (r j) (by omega : L ≤ j+1)
  have hcharges : ChargesVanish A r := charges_tendsto_zero_of_prefix_tests A r htests
  obtain ⟨phi,hphi,E,hE,_hInt,hconv,hzero⟩ :=
    varying_regular_cuts_monotone_subsequence A r N hrpos hrTop B hreg hcapacity hcharges
  obtain ⟨S,hS,hES⟩ := classifies_symmetricHalfspaceModels E hE hzero
  have hconvS : Tendsto
      (fun j => localCutError (H+1) (r (phi j) : ℝ) (A (phi j)) S) atTop (𝓝 0) := by
    have heq : (fun j => localCutError (H+1) (r (phi j) : ℝ) (A (phi j)) S)=
        (fun j => localCutError (H+1) (r (phi j) : ℝ) (A (phi j)) E) := by
      funext j
      exact (localCutError_congr_ae (H+1) (r (phi j) : ℝ) (A (phi j)) hES).symm
    rw [heq]
    exact hconv (H+1)
  obtain ⟨P,hP,hPconv⟩ := exists_wide_planar_sequence_of_local_model_limit H
    (fun j => A (phi j)) (fun j => r (phi j)) (fun j => hrpos (phi j))
    (hrTop.comp hphi.tendsto_atTop) S hS hconvS
  have hsmall : ∀ᶠ j : ℕ in atTop,
      ((((A (phi j)∆P j)∩integerBox 2 (H*r (phi j))).card : ℝ)/(r (phi j) : ℝ)^6) <
        epsilon := hPconv.eventually (Iio_mem_nhds hepsilon)
  obtain ⟨j,hj⟩ := hsmall.exists
  have hrp : (0 : ℝ) < (r (phi j) : ℝ) := by
    exact_mod_cast (show 0 < r (phi j) by have h:=hrpos (phi j); omega)
  have he : (((A (phi j)∆P j)∩integerBox 2 (H*r (phi j))).card : ℝ) <
      epsilon*(r (phi j) : ℝ)^6 := (div_lt_iff₀ (pow_pos hrp 6)).mp hj
  obtain ⟨alpha,beta,gamma,d,hPeq⟩ := hP j
  apply hbad (phi j)
  refine ⟨alpha,beta,gamma,d,?_⟩
  simpa only [←hPeq,one_smul] using he

/-- ONE prefix precedes every actual LEFT center; the test radius is still r. -/
theorem exists_uniform_finite_wide_planar_test
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),
      n+1 ≤ r → SourceRegularThrough A B ((n+1)*r) → AnchoredPrefixChargeTests n A a r →
        WidePlanarApproximationAt H epsilon A a r := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_wide_planar_test_origin B H epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a r hr hreg htests
  have hreg' : SourceRegularThrough (a⁻¹ • A) B ((n+1)*r) :=
    L1RegularCutTranslations.sourceRegularThrough_left_smul A a⁻¹ B ((n+1)*r) hreg
  have htests' : PrefixChargeTests n (a⁻¹ • A) r := (recentered_prefix_tests n A a r).mpr htests
  obtain ⟨alpha,beta,gamma,d,herr⟩ := hn (a⁻¹ • A) r hr hreg' htests'
  refine ⟨fun j => alpha j+(gamma/2)*(a.y j : ℝ),
    fun j => beta j-(gamma/2)*(a.x j : ℝ),
    gamma,d-symmetricAffineValue alpha beta gamma 0 a,?_⟩
  have hcard := wide_recentered_disagreement_card A
    (symmetricPlanarBoxCut alpha beta gamma d (1 : Point 2) (H*r)) a (H*r)
  rw [smul_symmetricPlanarBoxCut] at hcard
  rw [hcard]
  simpa only [one_smul] using herr

/-- Retain the ORIGINAL 14R horizon and the explicit SAME-base-r guard. -/
theorem exists_fourteenR_local_wide_planar_test
    (B H : ℕ) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(R r : ℕ),
      n+1 ≤ r → (n+1)*r ≤ 14*R → SourceRegularThrough A B (14*R) →
      AnchoredPrefixChargeTests n A a r → WidePlanarApproximationAt H epsilon A a r := by
  obtain ⟨n,hn⟩ := exists_uniform_finite_wide_planar_test B H epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a R r hr hwindow hreg htests
  exact hn A a r hr (sourceRegularThrough_mono hreg hwindow) htests

end
end RicciVerification.HeisenbergWideDiscretePlanarApproximation
end

#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.WidePlanarApproximationAt
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.scaledUnitTile_subset_wide_collar
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.wide_tileIndex_mem_box_implies_mem_collar
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.wide_normalized_disagreement_le_sample_error
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.wide_normalized_disagreement_tendsto
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.exists_wide_planar_sequence_of_local_model_limit
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.wide_recentered_disagreement_card
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.exists_uniform_finite_wide_planar_test_origin
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.exists_uniform_finite_wide_planar_test
#print axioms RicciVerification.HeisenbergWideDiscretePlanarApproximation.exists_fourteenR_local_wide_planar_test
