module

public import RicciVerification.HeisenbergTileDilationContinuity
public import RicciVerification.L1CoarseQuantization
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite actual dilated-tile models and a finite decoded alphabet family.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream actual tiles, dilation, L1 indicator continuity
and common-ambient planning and is excluded from independent complete-body
reviews of this implementation. The author ran no Lean, SSH, native checks,
logs or Comparator.

The finite model uses the ACTUAL indicator of delta_s(coordinateUnitTile q),
with arbitrary signed lattice labels and arbitrary real coefficients.
The finite L1 triangle bound and a finite sum of the owned single-tile
L1 convergence theorem give continuity at every positive scale.
Real Bochner integration retains Zhouhang Zhou's, Yury Kudryashov's,
Sebastien Gouezel's, Remy Degenne's and the original Mathlib contributors'
Apache2 attribution. Finite norms, limits, finite-range/cardinality and
finite-type function APIs retain their original Lean/Mathlib attribution.

The alphabet coefficients are the ACTUAL unitMeanDecode from the owned
L1CoarseQuantization module; this is the decoder i.val/n, not an assumed
inverse or surjectivity theorem. Quantization error is not used here.
The finite family consists of whole scale-dependent profiles, so the
family and its cardinal bound are independent of any subsequent chosen
scale or scale sequence. Its cardinal is at most (n+1)^Q.card for every
natural n, including zero; all codes are enumerated, with no assertion
that arbitrary data attain them or that distinct codes give distinct models.

Every rank, including zero, is covered. The only measure is the canonical
ordinary product volume on CoordinateSpace m. Integrability and L1
continuity require positive scales. No raw-point instances, quotient-L1
isometry, true-filled-coarse-cell/ideal-cell equality, total boundedness,
compactness, classification or Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal Topology

namespace RicciVerification.HeisenbergFiniteTileModels
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergTileDilationContinuity

def tileIndicator {m : ℕ} (s : ℝ) (q : Lattice.Point m) :
    CoordinateSpace m→ℝ :=
  (dilatedTile s q).indicator (fun _ : CoordinateSpace m => (1 : ℝ))

theorem tileIndicator_eq_inverse {m : ℕ} {s : ℝ} (hs : 0<s)
    (q : Lattice.Point m) :
    tileIndicator s q=inverseTileIndicator s q :=
  (inverseTileIndicator_eq_indicator hs q).symm

theorem integrable_tileIndicator {m : ℕ} {s : ℝ} (hs : 0<s)
    (q : Lattice.Point m) :
    Integrable (tileIndicator s q) (volume : Measure (CoordinateSpace m)) := by
  rw [tileIndicator_eq_inverse hs]
  exact integrable_inverseTileIndicator hs q

theorem measurable_tileIndicator {m : ℕ} {s : ℝ} (hs : 0<s)
    (q : Lattice.Point m) :
    Measurable (tileIndicator s q) := by
  rw [tileIndicator_eq_inverse hs]
  exact measurable_inverseTileIndicator s q

theorem tendsto_integral_norm_sub_tileIndicator {m : ℕ} {s0 : ℝ}
    (hs0 : 0<s0) (q : Lattice.Point m) :
    Tendsto
      (fun s : ℝ => ∫x : CoordinateSpace m,
        ‖tileIndicator s q x-tileIndicator s0 q x‖ ∂volume)
      (𝓝 s0) (𝓝 0) := by
  simpa only [tileIndicator,Real.norm_eq_abs] using
    tendsto_integral_abs_sub_dilatedTile_indicator hs0 q

/-- Coefficients are indexed by the actual finite subtype Q, with no extension outside Q. -/
def finiteTileModel {m : ℕ} (Q : Finset (Lattice.Point m)) (c : Q→ℝ)
    (s : ℝ) (x : CoordinateSpace m) : ℝ :=
  ∑q : Q,c q*tileIndicator s q.val x

theorem integrable_finiteTileModel {m : ℕ} {s : ℝ} (hs : 0<s)
    (Q : Finset (Lattice.Point m)) (c : Q→ℝ) :
    Integrable (finiteTileModel Q c s) (volume : Measure (CoordinateSpace m)) := by
  unfold finiteTileModel
  exact integrable_finsetSum (Finset.univ : Finset Q)
    (fun q _ => (integrable_tileIndicator hs q.val).const_mul (c q))

theorem measurable_finiteTileModel {m : ℕ} {s : ℝ} (hs : 0<s)
    (Q : Finset (Lattice.Point m)) (c : Q→ℝ) :
    Measurable (finiteTileModel Q c s) := by
  unfold finiteTileModel
  exact (Finset.univ : Finset Q).measurable_sum
    (fun q _ => measurable_const.mul (measurable_tileIndicator hs q.val))

theorem finiteTileModel_norm_sub_le {m : ℕ}
    (Q : Finset (Lattice.Point m)) (c : Q→ℝ) (s t : ℝ) (x : CoordinateSpace m) :
    ‖finiteTileModel Q c s x-finiteTileModel Q c t x‖≤
      ∑q : Q,|c q| * ‖tileIndicator s q.val x-tileIndicator t q.val x‖ := by
  unfold finiteTileModel
  rw [←Finset.sum_sub_distrib]
  calc
    _≤∑q : Q,‖c q*tileIndicator s q.val x-c q*tileIndicator t q.val x‖ :=
      norm_sum_le _ _
    _=_ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [←mul_sub,norm_mul,Real.norm_eq_abs]

theorem integral_norm_sub_finiteTileModel_le {m : ℕ} {s t : ℝ}
    (hs : 0<s) (ht : 0<t) (Q : Finset (Lattice.Point m)) (c : Q→ℝ) :
    (∫x : CoordinateSpace m,
      ‖finiteTileModel Q c s x-finiteTileModel Q c t x‖ ∂volume)≤
        ∑q : Q,|c q| * (∫x : CoordinateSpace m,
          ‖tileIndicator s q.val x-tileIndicator t q.val x‖ ∂volume) := by
  have hleft :
      Integrable
        (fun x : CoordinateSpace m => ‖finiteTileModel Q c s x-finiteTileModel Q c t x‖)
        (volume : Measure (CoordinateSpace m)) :=
    ((integrable_finiteTileModel hs Q c).sub (integrable_finiteTileModel ht Q c)).norm
  have hi (q : Q) :
      Integrable
        (fun x : CoordinateSpace m =>
          |c q| * ‖tileIndicator s q.val x-tileIndicator t q.val x‖)
        (volume : Measure (CoordinateSpace m)) :=
    (((integrable_tileIndicator hs q.val).sub
      (integrable_tileIndicator ht q.val)).norm).const_mul |c q|
  have hright :
      Integrable
        (fun x : CoordinateSpace m =>
          ∑q : Q,|c q| * ‖tileIndicator s q.val x-tileIndicator t q.val x‖)
        (volume : Measure (CoordinateSpace m)) :=
    integrable_finsetSum (Finset.univ : Finset Q) (fun q _ => hi q)
  calc
    _≤(∫x : CoordinateSpace m,
        ∑q : Q,|c q| * ‖tileIndicator s q.val x-tileIndicator t q.val x‖ ∂volume) :=
      integral_mono hleft hright (fun x => finiteTileModel_norm_sub_le Q c s t x)
    _=_ := by
      rw [integral_finsetSum (Finset.univ : Finset Q) (fun q _ => hi q)]
      simp only [integral_const_mul]

theorem tendsto_integral_norm_sub_finiteTileModel {m : ℕ} {s0 : ℝ}
    (hs0 : 0<s0) (Q : Finset (Lattice.Point m)) (c : Q→ℝ) :
    Tendsto
      (fun s : ℝ => ∫x : CoordinateSpace m,
        ‖finiteTileModel Q c s x-finiteTileModel Q c s0 x‖ ∂volume)
      (𝓝 s0) (𝓝 0) := by
  have hq (q : Q) :
      Tendsto
        (fun s : ℝ => |c q| * (∫x : CoordinateSpace m,
          ‖tileIndicator s q.val x-tileIndicator s0 q.val x‖ ∂volume))
        (𝓝 s0) (𝓝 0) := by
    have hc : Tendsto (fun _s : ℝ => |c q|) (𝓝 s0) (𝓝 |c q|) :=
      tendsto_const_nhds
    simpa only [mul_zero] using hc.mul
      (tendsto_integral_norm_sub_tileIndicator hs0 q.val)
  have hsum :
      Tendsto
        (fun s : ℝ => ∑q : Q,|c q| * (∫x : CoordinateSpace m,
          ‖tileIndicator s q.val x-tileIndicator s0 q.val x‖ ∂volume))
        (𝓝 s0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset Q) (fun q _ => hq q)
  have hpos : ∀ᶠ s : ℝ in 𝓝 s0,0<s := isOpen_Ioi.mem_nhds hs0
  exact squeeze_zero'
    (Filter.Eventually.of_forall (fun s => integral_nonneg
      (fun x : CoordinateSpace m => norm_nonneg
        (finiteTileModel Q c s x-finiteTileModel Q c s0 x))))
    (hpos.mono (fun s hs => integral_norm_sub_finiteTileModel_le hs hs0 Q c))
    hsum

theorem tendsto_integral_abs_sub_finiteTileModel {m : ℕ} {s0 : ℝ}
    (hs0 : 0<s0) (Q : Finset (Lattice.Point m)) (c : Q→ℝ) :
    Tendsto
      (fun s : ℝ => ∫x : CoordinateSpace m,
        |finiteTileModel Q c s x-finiteTileModel Q c s0 x| ∂volume)
      (𝓝 s0) (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using
    tendsto_integral_norm_sub_finiteTileModel hs0 Q c

/-- A whole scale-dependent profile decoded from the actual finite alphabet. -/
def alphabetTileProfile {m : ℕ} (Q : Finset (Lattice.Point m)) (n : ℕ)
    (code : Q→Fin (n+1)) : ℝ→CoordinateSpace m→ℝ :=
  finiteTileModel Q (fun q => L1Perimeter.unitMeanDecode n (code q))

/-- The family is chosen before any scale or subsequent scale sequence. -/
def alphabetTileProfiles {m : ℕ} (Q : Finset (Lattice.Point m)) (n : ℕ) :
    Set (ℝ→CoordinateSpace m→ℝ) :=
  Set.range (alphabetTileProfile Q n)

theorem alphabetTileProfiles_finite {m : ℕ}
    (Q : Finset (Lattice.Point m)) (n : ℕ) :
    (alphabetTileProfiles Q n).Finite :=
  Set.finite_range (alphabetTileProfile Q n)

theorem alphabetTileProfiles_card_le {m : ℕ}
    (Q : Finset (Lattice.Point m)) (n : ℕ) :
    Nat.card (alphabetTileProfiles Q n)≤(n+1)^Q.card := by
  classical
  let π : (Q→Fin (n+1))→alphabetTileProfiles Q n :=
    fun code => ⟨alphabetTileProfile Q n code,⟨code,rfl⟩⟩
  have hπ : Function.Surjective π := by
    rintro ⟨f,hf⟩
    rcases hf with ⟨code,hcode⟩
    refine ⟨code,?_⟩
    exact Subtype.ext hcode
  calc
    Nat.card (alphabetTileProfiles Q n)≤Nat.card (Q→Fin (n+1)) :=
      Nat.card_le_card_of_surjective π hπ
    _=(n+1)^Q.card := by
      rw [Nat.card_eq_fintype_card]
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

theorem integrable_alphabetTileProfile {m : ℕ} {s : ℝ} (hs : 0<s)
    (Q : Finset (Lattice.Point m)) (n : ℕ) (code : Q→Fin (n+1)) :
    Integrable (alphabetTileProfile Q n code s)
      (volume : Measure (CoordinateSpace m)) :=
  integrable_finiteTileModel hs Q
    (fun q => L1Perimeter.unitMeanDecode n (code q))

theorem tendsto_integral_norm_sub_alphabetTileProfile {m : ℕ} {s0 : ℝ}
    (hs0 : 0<s0) (Q : Finset (Lattice.Point m)) (n : ℕ)
    (code : Q→Fin (n+1)) :
    Tendsto
      (fun s : ℝ => ∫x : CoordinateSpace m,
        ‖alphabetTileProfile Q n code s x-alphabetTileProfile Q n code s0 x‖ ∂volume)
      (𝓝 s0) (𝓝 0) :=
  tendsto_integral_norm_sub_finiteTileModel hs0 Q
    (fun q => L1Perimeter.unitMeanDecode n (code q))

theorem tendsto_integral_norm_sub_alphabetTileProfile_comp
    {m : ℕ} {ι : Type*} {l : Filter ι} {scales : ι→ℝ} {s0 : ℝ}
    (hs0 : 0<s0) (hscales : Tendsto scales l (𝓝 s0))
    (Q : Finset (Lattice.Point m)) (n : ℕ) (code : Q→Fin (n+1)) :
    Tendsto
      (fun i : ι => ∫x : CoordinateSpace m,
        ‖alphabetTileProfile Q n code (scales i) x-
          alphabetTileProfile Q n code s0 x‖ ∂volume)
      l (𝓝 0) :=
  (tendsto_integral_norm_sub_alphabetTileProfile hs0 Q n code).comp hscales

/-- The zero-resolution decoder is total division; no quantization-error claim uses n=0. -/
theorem alphabetTileProfile_zero_resolution {m : ℕ}
    (Q : Finset (Lattice.Point m)) (code : Q→Fin (0+1)) :
    alphabetTileProfile Q 0 code=(fun _s : ℝ => fun _x : CoordinateSpace m => (0 : ℝ)) := by
  funext s x
  simp only [alphabetTileProfile,finiteTileModel,L1Perimeter.unitMeanDecode,
    Nat.cast_zero,div_zero,zero_mul,Finset.sum_const_zero]

end
end RicciVerification.HeisenbergFiniteTileModels

#print axioms RicciVerification.HeisenbergFiniteTileModels.tileIndicator
#print axioms RicciVerification.HeisenbergFiniteTileModels.tileIndicator_eq_inverse
#print axioms RicciVerification.HeisenbergFiniteTileModels.integrable_tileIndicator
#print axioms RicciVerification.HeisenbergFiniteTileModels.measurable_tileIndicator
#print axioms RicciVerification.HeisenbergFiniteTileModels.tendsto_integral_norm_sub_tileIndicator
#print axioms RicciVerification.HeisenbergFiniteTileModels.finiteTileModel
#print axioms RicciVerification.HeisenbergFiniteTileModels.integrable_finiteTileModel
#print axioms RicciVerification.HeisenbergFiniteTileModels.measurable_finiteTileModel
#print axioms RicciVerification.HeisenbergFiniteTileModels.finiteTileModel_norm_sub_le
#print axioms RicciVerification.HeisenbergFiniteTileModels.integral_norm_sub_finiteTileModel_le
#print axioms RicciVerification.HeisenbergFiniteTileModels.tendsto_integral_norm_sub_finiteTileModel
#print axioms RicciVerification.HeisenbergFiniteTileModels.tendsto_integral_abs_sub_finiteTileModel
#print axioms RicciVerification.HeisenbergFiniteTileModels.alphabetTileProfile
#print axioms RicciVerification.HeisenbergFiniteTileModels.alphabetTileProfiles
#print axioms RicciVerification.HeisenbergFiniteTileModels.alphabetTileProfiles_finite
#print axioms RicciVerification.HeisenbergFiniteTileModels.alphabetTileProfiles_card_le
#print axioms RicciVerification.HeisenbergFiniteTileModels.integrable_alphabetTileProfile
#print axioms RicciVerification.HeisenbergFiniteTileModels.tendsto_integral_norm_sub_alphabetTileProfile
#print axioms RicciVerification.HeisenbergFiniteTileModels.tendsto_integral_norm_sub_alphabetTileProfile_comp
#print axioms RicciVerification.HeisenbergFiniteTileModels.alphabetTileProfile_zero_resolution