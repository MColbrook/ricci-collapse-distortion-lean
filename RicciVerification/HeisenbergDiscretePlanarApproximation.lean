module

public import RicciVerification.HeisenbergFiniteChargeApproximation
public import RicciVerification.HeisenbergHalfspaceTileSampling
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Uniform finite tests yield ACTUAL discrete planar approximation.

Author: lean_reuse_review Codex AI, exclusively authorized to author this ONE
new source-only draft. The author previously supplied the vertical/planar band
lemmas, several symmetric-coordinate/measure and classification adapters, and
CK/incidence/reuse research. The author is excluded from independent review of
these new bodies. No Lean, SSH, native check, native log, kernel replay or
Comparator was run by this author.

The varying-cut contradiction and prefix/charge compactness assembly are adapted
from the mathematical_review-authored HeisenbergFiniteChargeApproximation,
with its separately credited primary elaboration fixes. Actual fixed-halfspace
sampling, including the signed floor/central correction and the coefficient
conversion, is reused from mathematical_review's HeisenbergHalfspaceTileSampling.
Actual unit tiles, left factorization, product volume, dilation mass, finite
region lifts, source regularity and left translations retain their separately
recorded author/primary-fix provenance.

Canonical set-integral/indicator and integrability APIs retain the Apache 2.0
notices of Zhouhang Zhou, Yury Kudryashov, Remy Degenne and original Mathlib
contributors. Pointwise finite-set actions retain Floris van Doorn and
Yael Dillies' Apache 2.0 attribution. No external proof is hidden as a new axiom.

The new geometric bridge uses TRUE fine tiles, not ideal coarse boxes. If an
actual source index lies in integerBox(2r), r>=1, its normalized tile has
horizontal absolute coordinates <=3 and raw central absolute coordinate
<=4+4/r+1/r^2<=9. Therefore the entire tile lies in coordinateBox(2,4).
The actual finite region-lift integral is exactly disagreement-cardinality/r^6.
Its collar bound compares only those indices with an UNCLIPPED point sample;
the planar cut is clipped to integerBox(2r) only for the discrete conclusion.

For a fixed limiting symmetric halfspace, the proved sampling L1 theorem on
the collar supplies convergence. No uniform strip rate in the functional or
level is needed. A varying-cut compactness contradiction selects ONE prefix
before all global cuts, centers and natural radii. The zero-defect classifier
remains an explicit auxiliary input; no classification, bad-profile
preservation, corona or NY theorem is assumed or asserted here.

Left translating the sampled planar cut gives a genuine symmetricPlanarBoxCut:
its coefficients include the actual symplectic central correction. Arbitrary
central coefficient is retained, as are clipped empty/full alternatives.
The final smaller-local-scale form keeps the ORIGINAL 14*R source horizon and
uses only the explicit guard (n+1)*rho<=14*R.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option Elab.async false
open Set Filter MeasureTheory
open scoped Topology Pointwise symmDiff BigOperators
namespace RicciVerification.HeisenbergDiscretePlanarApproximation
noncomputable section
open Lattice L1Perimeter HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergUnitTiles HeisenbergUnitTileMeasure HeisenbergTileLift
open HeisenbergScaledTileLift HeisenbergFiniteRegionLift
open HeisenbergCoordinateBoxes HeisenbergCoordinateBoxApproximation
open HeisenbergTileRightAction HeisenbergHalfspaceTileSampling
open HeisenbergFiniteChargeApproximation
attribute [local instance] Classical.propDecidable

def IsPlanarBoxAlternative (a : Point 2) (r : ℕ) (P : Finset (Point 2)) : Prop :=
  P=∅ ∨ P=a • integerBox 2 (2*r) ∨
    ∃(alpha beta : Fin 2→ℝ)(c d : ℝ),
      P=symmetricPlanarBoxCut alpha beta c d a (2*r)

/-- The recentered functional, evaluated at a*q, is the original at q. -/
theorem symmetricAffineValue_recenter
    (alpha beta : Fin 2→ℝ) (c d : ℝ) (a q : Point 2) :
    symmetricAffineValue
      (fun j => alpha j+(c/2)*(a.y j : ℝ))
      (fun j => beta j-(c/2)*(a.x j : ℝ))
      c (d-symmetricAffineValue alpha beta c 0 a) (a*q)=
        symmetricAffineValue alpha beta c d q := by
  unfold symmetricAffineValue
  rw [doubledSymmetricZ_mul]
  simp only [mul_x,mul_y,Fin.sum_univ_two,doubledSymmetricZ]
  push_cast
  ring

theorem smul_symmetricPlanarBoxCut
    (alpha beta : Fin 2→ℝ) (c d : ℝ) (a : Point 2) (R : ℕ) :
    a • symmetricPlanarBoxCut alpha beta c d (1 : Point 2) R=
      symmetricPlanarBoxCut
        (fun j => alpha j+(c/2)*(a.y j : ℝ))
        (fun j => beta j-(c/2)*(a.x j : ℝ))
        c (d-symmetricAffineValue alpha beta c 0 a) a R := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_smul_finset.mp hp
    rw [mem_symmetricPlanarBoxCut] at hq ⊢
    refine ⟨Finset.mem_smul_finset.mpr ⟨q,?_,rfl⟩,?_⟩
    · simpa only [one_smul] using hq.1
    · change 0<symmetricAffineValue
        (fun j => alpha j+(c/2)*(a.y j : ℝ))
        (fun j => beta j-(c/2)*(a.x j : ℝ))
        c (d-symmetricAffineValue alpha beta c 0 a) (a*q)
      rw [symmetricAffineValue_recenter]
      exact hq.2
  · intro hp
    rw [mem_symmetricPlanarBoxCut] at hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_smul_finset.mp hp.1
    apply Finset.mem_smul_finset.mpr
    refine ⟨q,?_,rfl⟩
    rw [mem_symmetricPlanarBoxCut]
    refine ⟨by simpa only [one_smul] using hq,?_⟩
    have hv := hp.2
    change 0<symmetricAffineValue
      (fun j => alpha j+(c/2)*(a.y j : ℝ))
      (fun j => beta j-(c/2)*(a.x j : ℝ))
      c (d-symmetricAffineValue alpha beta c 0 a) (a*q) at hv
    rw [symmetricAffineValue_recenter] at hv
    exact hv

theorem planarAlternative_left_smul (a : Point 2) (r : ℕ)
    (P : Finset (Point 2)) (hP : IsPlanarBoxAlternative 1 r P) :
    IsPlanarBoxAlternative a r (a • P) := by
  rcases hP with h|h|⟨alpha,beta,c,d,rfl⟩
  · left
    rw [h,Finset.smul_finset_empty]
  · right
    left
    simpa only [one_smul] using congrArg (fun Q : Finset (Point 2) => a • Q) h
  · right
    right
    exact ⟨_,_,c,_,smul_symmetricPlanarBoxCut alpha beta c d a (2*r)⟩

theorem recentered_disagreement_card (A P : Finset (Point 2))
    (a : Point 2) (r : ℕ) :
    ((A∆(a • P))∩(a • integerBox 2 (2*r))).card=
      ((((a⁻¹ • A)∆P)∩integerBox 2 (2*r)).card) := by
  have hA : a • (a⁻¹ • A)=A := by
    simp only [smul_smul,mul_inv_cancel,one_smul]
  calc
    _=(a • (((a⁻¹ • A)∆P)∩integerBox 2 (2*r))).card := by
      rw [Finset.smul_finset_inter,Finset.smul_finset_symmDiff,hA]
    _=_ := Finset.card_smul_finset a _

/-- A collar for every TRUE fine tile over the enlarged discrete source box. -/
theorem scaledUnitTile_subset_collar {r : ℕ} (hr : 1≤r)
    (q : Point 2) (hq : q∈integerBox 2 (2*r)) :
    scaledUnitTile (r : ℝ) q⊆coordinateBox 2 4 := by
  have hrR : (1 : ℝ)≤(r : ℝ) := by exact_mod_cast hr
  have hrp : 0<(r : ℝ) := by linarith only [hrR]
  have hqb := (mem_integerBox q).mp hq
  have hqx (j : Fin 2) : |(q.x j : ℝ)|≤2*(r : ℝ) := by
    exact_mod_cast hqb.1 j
  have hqy (j : Fin 2) : |(q.y j : ℝ)|≤2*(r : ℝ) := by
    exact_mod_cast hqb.2.1 j
  have hqz : |(q.z : ℝ)|≤4*(r : ℝ)^2 := by
    have h : |(q.z : ℝ)|≤(((2*r : ℕ) : ℝ))^2 := by
      exact_mod_cast hqb.2.2
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at h
    nlinarith only [h]
  rintro x ⟨y,hy,rfl⟩
  rw [coordinateUnitTile_eq_left_image] at hy
  obtain ⟨u,hu,rfl⟩ := hy
  have hub := (mem_coordinateUnitBox u).mp hu
  have hux (j : Fin 2) : |u.1.1 j|≤1 := by
    rw [abs_of_nonneg (hub.1 j).1]
    exact (hub.1 j).2.le
  have huy (j : Fin 2) : |u.1.2 j|≤1 := by
    rw [abs_of_nonneg (hub.2.1 j).1]
    exact (hub.2.1 j).2.le
  have huz : |u.2|≤1 := by
    rw [abs_of_nonneg hub.2.2.1]
    exact hub.2.2.2.le
  have hprod (j : Fin 2) : |(q.x j : ℝ)*u.1.2 j|≤2*(r : ℝ) := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul (hqx j) (huy j) (abs_nonneg _) (by positivity : (0 : ℝ)≤2*(r : ℝ))
  apply (mem_coordinateBox _).mpr
  refine ⟨?_,?_,?_⟩
  · intro j
    change |(r : ℝ)⁻¹*((q.x j : ℝ)+u.1.1 j)|≤(4 : ℝ)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hrp)]
    have hs : |(q.x j : ℝ)+u.1.1 j|≤3*(r : ℝ) := by
      have ht := abs_add_le (q.x j : ℝ) (u.1.1 j)
      linarith only [ht,hqx j,hux j,hrR]
    calc
      _≤(r : ℝ)⁻¹*(3*(r : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hrp.le)
      _=3 := by field_simp [hrp.ne'] <;> ring
      _≤4 := by norm_num
  · intro j
    change |(r : ℝ)⁻¹*((q.y j : ℝ)+u.1.2 j)|≤(4 : ℝ)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hrp)]
    have hs : |(q.y j : ℝ)+u.1.2 j|≤3*(r : ℝ) := by
      have ht := abs_add_le (q.y j : ℝ) (u.1.2 j)
      linarith only [ht,hqy j,huy j,hrR]
    calc
      _≤(r : ℝ)⁻¹*(3*(r : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hrp.le)
      _=3 := by field_simp [hrp.ne'] <;> ring
      _≤4 := by norm_num
  · change |((r : ℝ)⁻¹)^2*
        ((q.z : ℝ)+u.2+∑j : Fin 2,(q.x j : ℝ)*u.1.2 j)|≤(4 : ℝ)^2
    rw [Fin.sum_univ_two,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hrr : (r : ℝ)≤(r : ℝ)^2 := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.mpr hrR)]
    have hs :
        |(q.z : ℝ)+u.2+
          ((q.x 0 : ℝ)*u.1.2 0+(q.x 1 : ℝ)*u.1.2 1)|≤9*(r : ℝ)^2 := by
      have h1 := abs_add_le ((q.z : ℝ)+u.2)
        ((q.x 0 : ℝ)*u.1.2 0+(q.x 1 : ℝ)*u.1.2 1)
      have h2 := abs_add_le (q.z : ℝ) u.2
      have h3 := abs_add_le ((q.x 0 : ℝ)*u.1.2 0) ((q.x 1 : ℝ)*u.1.2 1)
      nlinarith only [h1,h2,h3,hqz,huz,hprod 0,hprod 1,hrr,hrR]
    calc
      _≤((r : ℝ)⁻¹)^2*(9*(r : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _=9 := by field_simp [hrp.ne'] <;> ring
      _≤(4 : ℝ)^2 := by norm_num

theorem tileIndex_mem_box_implies_mem_collar {r : ℕ} (hr : 1≤r)
    (x : CoordinateSpace 2)
    (hx : scaledTileIndex (r : ℝ) x∈integerBox 2 (2*r)) :
    x∈coordinateBox 2 4 := by
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  apply scaledUnitTile_subset_collar hr (scaledTileIndex (r : ℝ) x) hx
  exact (mem_scaledUnitTile_iff hrp _ x).mpr rfl

/-- Exact finite mass, bounded by error against an UNCLIPPED sample on the collar. -/
theorem normalized_disagreement_le_sample_error {r : ℕ} (hr : 1≤r)
    (A P : Finset (Point 2)) (sample : CoordinateSpace 2→ℝ)
    (hsample : IntegrableOn sample (coordinateBox 2 4) (volume : Measure (CoordinateSpace 2)))
    (hmatch : ∀x : CoordinateSpace 2,
      scaledTileIndex (r : ℝ) x∈integerBox 2 (2*r) →
        scaledCutFunction (r : ℝ) P x=sample x) :
    ((((A∆P)∩integerBox 2 (2*r)).card : ℝ)/(r : ℝ)^6)≤
      ∫x in coordinateBox 2 4,‖scaledCutFunction (r : ℝ) A x-sample x‖ ∂volume := by
  have hrp : 0<(r : ℝ) := by exact_mod_cast (show 0<r by omega)
  let D := integerBox 2 (2*r)
  let F : Point 2→ℝ := fun q => cutIndicator A q-cutIndicator P q
  let u : CoordinateSpace 2→ℝ := scaledRegionLift (r : ℝ) D F
  let g : CoordinateSpace 2→ℝ := fun x => ‖scaledCutFunction (r : ℝ) A x-sample x‖
  have hi : Integrable (fun x : CoordinateSpace 2 => ‖u x‖)
      (volume : Measure (CoordinateSpace 2)) :=
    integrable_norm_scaledRegionLift hrp D F
  have hg : IntegrableOn g (coordinateBox 2 4) (volume : Measure (CoordinateSpace 2)) :=
    ((integrable_scaledCutFunction hrp A).integrableOn.sub hsample).norm
  have hgi : Integrable ((coordinateBox 2 4).indicator g)
      (volume : Measure (CoordinateSpace 2)) :=
    (integrable_indicator_iff (measurableSet_coordinateBox 2 4)).mpr hg
  have hpoint (x : CoordinateSpace 2) : ‖u x‖≤(coordinateBox 2 4).indicator g x := by
    by_cases hx : scaledTileIndex (r : ℝ) x∈D
    · have hxc := tileIndex_mem_box_implies_mem_collar hr x hx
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
      simpa only [he,g] using
        (le_refl ‖scaledCutFunction (r : ℝ) A x-sample x‖)
    · have he : u x=0 := by
        change (if scaledTileIndex (r : ℝ) x∈D then F _ else 0)=0
        rw [if_neg hx]
      rw [he,norm_zero]
      by_cases hxc : x∈coordinateBox 2 4
      · rw [Set.indicator_of_mem hxc]
        exact norm_nonneg _
      · simpa only [Set.indicator_of_notMem hxc] using (le_refl (0 : ℝ))
  have hmass :
      (∫x : CoordinateSpace 2,‖u x‖ ∂volume)=
        ((((A∆P)∩integerBox 2 (2*r)).card : ℝ)/(r : ℝ)^6) := by
    change (∫x : CoordinateSpace 2,
      ‖scaledRegionLift (r : ℝ) D (fun q => cutIndicator A q-cutIndicator P q) x‖ ∂volume)=_
    rw [integral_norm_scaledRegionLift hrp,cut_l1_on_eq_disagreement_card]
    change ((r : ℝ)^6)⁻¹*((((A∆P)∩integerBox 2 (2*r)).card : ℝ))=_
    rw [div_eq_mul_inv,mul_comm]
  have h := integral_mono hi hgi hpoint
  rw [hmass,integral_indicator (measurableSet_coordinateBox 2 4)] at h
  exact h

theorem normalized_disagreement_tendsto
    (A P : ℕ→Finset (Point 2)) (r : ℕ→ℕ) (hr : ∀j,1≤r j)
    (S : Set (CoordinateSpace 2)) (hS : MeasurableSet S)
    (sample : ℕ→CoordinateSpace 2→ℝ)
    (hsample : ∀j,IntegrableOn (sample j) (coordinateBox 2 4)
      (volume : Measure (CoordinateSpace 2)))
    (hmatch : ∀j (x : CoordinateSpace 2),
      scaledTileIndex (r j : ℝ) x∈integerBox 2 (2*r j) →
        scaledCutFunction (r j : ℝ) (P j) x=sample j x)
    (hconv : Tendsto (fun j => localCutError 4 (r j : ℝ) (A j) S) atTop (𝓝 0))
    (hsampleConv : Tendsto
      (fun j => ∫x in coordinateBox 2 4,
        ‖sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 0)) :
    Tendsto
      (fun j => ((((A j∆P j)∩integerBox 2 (2*r j)).card : ℝ)/(r j : ℝ)^6))
      atTop (𝓝 0) := by
  have hSInt : IntegrableOn
      (S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)))
      (coordinateBox 2 4) (volume : Measure (CoordinateSpace 2)) :=
    (integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top 2 4)).indicator hS
  have hbound (j : ℕ) :
      ((((A j∆P j)∩integerBox 2 (2*r j)).card : ℝ)/(r j : ℝ)^6)≤
        localCutError 4 (r j : ℝ) (A j) S+
          ∫x in coordinateBox 2 4,
            ‖sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume := by
    have hrp : 0<(r j : ℝ) := by exact_mod_cast (show 0<r j by have h:=hr j;omega)
    have hAInt : IntegrableOn (scaledCutFunction (r j : ℝ) (A j))
        (coordinateBox 2 4) (volume : Measure (CoordinateSpace 2)) :=
      (integrable_scaledCutFunction hrp (A j)).integrableOn
    have h1 : Integrable
        (fun x : CoordinateSpace 2 => ‖scaledCutFunction (r j : ℝ) (A j) x-
          S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖)
        (volume.restrict (coordinateBox 2 4)) := (hAInt.sub hSInt).norm
    have h2 : Integrable
        (fun x : CoordinateSpace 2 => ‖sample j x-
          S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖)
        (volume.restrict (coordinateBox 2 4)) := ((hsample j).sub hSInt).norm
    have htri :
        (∫x in coordinateBox 2 4,‖scaledCutFunction (r j : ℝ) (A j) x-sample j x‖ ∂volume)≤
          ∫x in coordinateBox 2 4,
            (‖scaledCutFunction (r j : ℝ) (A j) x-
                S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖+
              ‖sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖) ∂volume := by
      apply integral_mono (hAInt.sub (hsample j)).norm (h1.add h2)
      intro x
      change ‖scaledCutFunction (r j : ℝ) (A j) x-sample j x‖≤_
      calc
        _=‖(scaledCutFunction (r j : ℝ) (A j) x-
              S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x)-
            (sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x)‖ := by
          congr 1
          ring
        _≤_ := norm_sub_le _ _
    rw [integral_add h1 h2] at htri
    exact (normalized_disagreement_le_sample_error (hr j) (A j) (P j)
      (sample j) (hsample j) (hmatch j)).trans htri
  have ht := hconv.add hsampleConv
  have ht0 : Tendsto
      (fun j => localCutError 4 (r j : ℝ) (A j) S+
        ∫x in coordinateBox 2 4,
          ‖sample j x-S.indicator (fun _ : CoordinateSpace 2 => (1 : ℝ)) x‖ ∂volume)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using ht
  exact squeeze_zero
    (fun j => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    hbound ht0

/-- Fixed-limit sampling; the limiting functional is chosen BEFORE the sequence
index. It may have any central coefficient. Empty/full models are also sampled. -/
theorem exists_planar_sequence_of_local_model_limit
    (A : ℕ→Finset (Point 2)) (r : ℕ→ℕ) (hr : ∀j,1≤r j)
    (hrTop : Tendsto r atTop atTop)
    (S : Set (CoordinateSpace 2)) (hS : S∈symmetricHalfspaceModels)
    (hconv : Tendsto (fun j => localCutError 4 (r j : ℝ) (A j) S) atTop (𝓝 0)) :
    ∃P : ℕ→Finset (Point 2),
      (∀j,IsPlanarBoxAlternative 1 (r j) (P j)) ∧
        Tendsto
          (fun j => ((((A j∆P j)∩integerBox 2 (2*r j)).card : ℝ)/(r j : ℝ)^6))
          atTop (𝓝 0) := by
  rcases hS with hEmpty|hFull|⟨f,c,hf,hHalf⟩
  · subst S
    let P : ℕ→Finset (Point 2) := fun _ => ∅
    refine ⟨P,fun _ => Or.inl rfl,?_⟩
    apply normalized_disagreement_tendsto A P r hr ∅ MeasurableSet.empty
      (fun _ _ => (0 : ℝ))
    · intro j
      exact integrableOn_const (C:=(0 : ℝ)) (coordinateBox_volume_ne_top 2 4)
    · intro j x _hx
      simp only [P,scaledCutFunction_apply,cutIndicator,Finset.notMem_empty,if_false]
    · exact hconv
    · simpa only [Set.indicator_empty,Pi.zero_apply,sub_zero,norm_zero,integral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · subst S
    let P : ℕ→Finset (Point 2) := fun j => integerBox 2 (2*r j)
    refine ⟨P,fun _ => Or.inr (Or.inl (by simp only [P,one_smul])),?_⟩
    apply normalized_disagreement_tendsto A P r hr univ MeasurableSet.univ
      (fun _ _ => (1 : ℝ))
    · intro j
      exact integrableOn_const (C:=(1 : ℝ)) (coordinateBox_volume_ne_top 2 4)
    · intro j x hx
      rw [scaledCutFunction_apply]
      change cutIndicator (integerBox 2 (2*r j)) (scaledTileIndex (r j : ℝ) x)=1
      simp only [cutIndicator,if_pos hx]
    · exact hconv
    · simpa only [Set.indicator_univ,sub_self,norm_zero,integral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · subst S
    let P : ℕ→Finset (Point 2) := fun j => finiteHalfcut (r j : ℝ) (2*r j) f c
    refine ⟨P,?_,?_⟩
    · intro j
      right
      right
      exact ⟨_,_,_,_,finiteHalfcut_eq_symmetricPlanarBoxCut (r j : ℝ) (2*r j) f c⟩
    · apply normalized_disagreement_tendsto A P r hr (symmetricHalfspace f c)
        (measurableSet_symmetricHalfspace f c)
        (fun j => sampledHalfspace (r j : ℝ) f c)
      · intro j
        exact sampledHalfspace_integrableOn_box (hr j) 4 f c
      · intro j x hx
        exact finiteHalfcut_lift_eq_sampled (r j : ℝ) (2*r j) f c x hx
      · exact hconv
      · exact sampledHalfspace_L1_tendsto r hr hrTop f hf c 4

/-- ONE finite prefix before every actual varying cut and natural radius. -/
theorem exists_uniform_finite_discrete_planar_test_origin
    (hclass : ClassifiesZeroBoxDefects symmetricHalfspaceModels)
    (B : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(r : ℕ),
      n+1≤r → SourceRegularThrough A B ((n+1)*r) → PrefixChargeTests n A r →
        ∃P : Finset (Point 2),IsPlanarBoxAlternative 1 r P ∧
          (((A∆P)∩integerBox 2 (2*r)).card : ℝ)<epsilon*(r : ℝ)^6 := by
  classical
  by_contra hfail
  push_neg at hfail
  choose A r hr hreg htests hbad using hfail
  let N : ℕ→ℕ := fun j => (j+1)*r j
  have hrpos (j : ℕ) : 1≤r j := by
    have hj := hr j
    omega
  have hshift : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have hrTop : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr hshift
  have hcapacity : ∀L : ℕ,∀ᶠ j : ℕ in atTop,L*r j≤N j := by
    intro L
    filter_upwards [eventually_ge_atTop L] with j hj
    dsimp only [N]
    exact Nat.mul_le_mul_right (r j) (by omega : L≤j+1)
  have hcharges : ChargesVanish A r :=
    charges_tendsto_zero_of_prefix_tests A r htests
  obtain ⟨phi,hphi,E,hE,_hInt,hconv,hzero⟩ :=
    varying_regular_cuts_monotone_subsequence A r N hrpos hrTop B hreg hcapacity hcharges
  obtain ⟨S,hS,hES⟩ := hclass E hE hzero
  have hconvS :
      Tendsto (fun j => localCutError 4 (r (phi j) : ℝ) (A (phi j)) S)
        atTop (𝓝 0) := by
    have heq :
        (fun j => localCutError 4 (r (phi j) : ℝ) (A (phi j)) S)=
          (fun j => localCutError 4 (r (phi j) : ℝ) (A (phi j)) E) := by
      funext j
      exact (localCutError_congr_ae 4 (r (phi j) : ℝ) (A (phi j)) hES).symm
    rw [heq]
    exact hconv 4
  obtain ⟨P,hP,hPconv⟩ :=
    exists_planar_sequence_of_local_model_limit
      (fun j => A (phi j)) (fun j => r (phi j)) (fun j => hrpos (phi j))
      (hrTop.comp hphi.tendsto_atTop) S hS hconvS
  have hsmall : ∀ᶠ j : ℕ in atTop,
      ((((A (phi j)∆P j)∩integerBox 2 (2*r (phi j))).card : ℝ)/(r (phi j) : ℝ)^6)<epsilon :=
    hPconv.eventually (Iio_mem_nhds hepsilon)
  obtain ⟨j,hj⟩ := hsmall.exists
  have hrp : 0<(r (phi j) : ℝ) := by
    exact_mod_cast (show 0<r (phi j) by have h:=hrpos (phi j);omega)
  have he : (((A (phi j)∆P j)∩integerBox 2 (2*r (phi j))).card : ℝ)<
      epsilon*(r (phi j) : ℝ)^6 :=
    (div_lt_iff₀ (pow_pos hrp 6)).mp hj
  exact (not_lt_of_ge (hbad (phi j) (P j) (hP j))) he

/-- The same prefix is uniform before every actual LEFT center. -/
theorem exists_uniform_finite_discrete_planar_test
    (hclass : ClassifiesZeroBoxDefects symmetricHalfspaceModels)
    (B : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(r : ℕ),
      n+1≤r → SourceRegularThrough A B ((n+1)*r) → AnchoredPrefixChargeTests n A a r →
        ∃P : Finset (Point 2),IsPlanarBoxAlternative a r P ∧
          (((A∆P)∩(a • integerBox 2 (2*r))).card : ℝ)<epsilon*(r : ℝ)^6 := by
  obtain ⟨n,hn⟩ :=
    exists_uniform_finite_discrete_planar_test_origin hclass B epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a r hr hreg htests
  have hreg' : SourceRegularThrough (a⁻¹ • A) B ((n+1)*r) :=
    L1RegularCutTranslations.sourceRegularThrough_left_smul A a⁻¹ B ((n+1)*r) hreg
  have htests' : PrefixChargeTests n (a⁻¹ • A) r :=
    (recentered_prefix_tests n A a r).mpr htests
  obtain ⟨P,hP,he⟩ := hn (a⁻¹ • A) r hr hreg' htests'
  refine ⟨a • P,planarAlternative_left_smul a r P hP,?_⟩
  rw [recentered_disagreement_card]
  exact he

/-- The original 14*R source horizon is retained; the guard is at local rho. -/
theorem exists_fourteenR_local_discrete_planar_test
    (hclass : ClassifiesZeroBoxDefects symmetricHalfspaceModels)
    (B : ℕ) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃n : ℕ,∀(A : Finset (Point 2))(a : Point 2)(R rho : ℕ),
      n+1≤rho → (n+1)*rho≤14*R → SourceRegularThrough A B (14*R) →
      AnchoredPrefixChargeTests n A a rho →
        ∃P : Finset (Point 2),IsPlanarBoxAlternative a rho P ∧
          (((A∆P)∩(a • integerBox 2 (2*rho))).card : ℝ)<epsilon*(rho : ℝ)^6 := by
  obtain ⟨n,hn⟩ :=
    exists_uniform_finite_discrete_planar_test hclass B epsilon hepsilon
  refine ⟨n,?_⟩
  intro A a R rho hrho hwindow hreg htests
  exact hn A a rho hrho (sourceRegularThrough_mono hreg hwindow) htests

end
end RicciVerification.HeisenbergDiscretePlanarApproximation
end

#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.IsPlanarBoxAlternative
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.symmetricAffineValue_recenter
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.smul_symmetricPlanarBoxCut
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.planarAlternative_left_smul
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.recentered_disagreement_card
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.scaledUnitTile_subset_collar
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.tileIndex_mem_box_implies_mem_collar
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.normalized_disagreement_le_sample_error
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.normalized_disagreement_tendsto
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.exists_planar_sequence_of_local_model_limit
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.exists_uniform_finite_discrete_planar_test_origin
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.exists_uniform_finite_discrete_planar_test
#print axioms RicciVerification.HeisenbergDiscretePlanarApproximation.exists_fourteenR_local_discrete_planar_test
