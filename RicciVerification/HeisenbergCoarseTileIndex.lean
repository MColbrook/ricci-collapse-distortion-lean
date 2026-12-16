module

public import RicciVerification.HeisenbergTranslatedCoarseBoundary
public import RicciVerification.HeisenbergFiniteRegionLift
public import RicciVerification.L1CoarseLabels
import Lean.Elab.Tactic.Omega

/-! Exact indexing of actual normalized LEFT coarse fillings.
Primary GPT-6 assembly reuses the owned ordered coarse factorization,
finite unit-tile partition, inverse dilation, finite coefficient mask and
source coarse means. Canonical finite maps, membership, indicator and
finite-sum interfaces preserve their original Lean/Mathlib authorship
and Apache2 attribution, including Mario Carneiro and Johannes Holzl.

The actual coarse index is computed from the actual fine tile index.
For every positive natural k and positive real r, membership in the true
normalized finite filling is EXACTLY equality of that coarse index.
These true fillings partition all product-coordinate points, at every
rank including zero and with arbitrary signed labels. No ideal-box
replacement is involved. A finite profile can consequently be written
as the corresponding finite sum of actual cell indicators. In H5 the
mean profile agrees with the actual discrete coarse approximation
where its quotient lies in the chosen label set. The word-ball wrapper
proves that condition in the fixed origin-centered label domain.
No compactness, convergence, raw-point instances, CC identification,
classification or Naor--Young endpoint is assumed or asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set
open scoped BigOperators
namespace RicciVerification.HeisenbergCoarseTileIndex
noncomputable section
open Lattice HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergFilledCuts HeisenbergTileLift HeisenbergScaledTileLift
open HeisenbergTranslatedCoarseBoundary HeisenbergFiniteRegionLift

 theorem point_mem_dilated_coarseCell_iff {m k : ℕ} (hk : 1≤k)
    (p q : Point m) :
    p∈(coarseRepresentatives m k).map (Equiv.mulLeft (integerDilate (k : ℤ) q)).toEmbedding ↔
      coarseQuotient (k : ℤ) p=q := by
  classical
  have hkZ : (0 : ℤ)<k := by omega
  constructor
  · intro hp
    obtain ⟨c,hc,he⟩ := Finset.mem_map.mp hp
    exact (coarse_left_unique hkZ p q c ((mem_coarseRepresentatives c).mp hc) he).1
  · intro hq
    apply Finset.mem_map.mpr
    refine ⟨coarseRemainder (k : ℤ) p,
      (mem_coarseRepresentatives _).mpr (coarseRemainder_isCoarse hkZ p),?_⟩
    change integerDilate (k : ℤ) q*coarseRemainder (k : ℤ) p=p
    simpa only [hq] using coarse_left_factorization (k : ℤ) p

def coarseCoordinateIndex {m : ℕ} (k : ℕ) (x : CoordinateSpace m) : Point m :=
  coarseQuotient (k : ℤ) (coordinateTileIndex x)

def scaledCoarseCoordinateIndex {m : ℕ} (r : ℝ) (k : ℕ)
    (x : CoordinateSpace m) : Point m :=
  coarseCoordinateIndex k (coordinateDilation r x)

theorem mem_translatedCoarseFilling_iff {m k : ℕ} (hk : 1≤k)
    (q : Point m) (x : CoordinateSpace m) :
    x∈translatedCoarseFilling k (integerDilate (k : ℤ) q) ↔ coarseCoordinateIndex k x=q := by
  unfold translatedCoarseFilling
  rw [mem_filledCut]
  exact point_mem_dilated_coarseCell_iff hk (coordinateTileIndex x) q

theorem mem_inverseDilation_image {m : ℕ} {r : ℝ} (hr : 0<r)
    (A : Set (CoordinateSpace m)) (x : CoordinateSpace m) :
    x∈coordinateDilation r⁻¹ '' A ↔ coordinateDilation r x∈A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [coordinateDilation_inv_right hr.ne'] using hy
  · intro hx
    exact ⟨coordinateDilation r x,hx,coordinateDilation_inv_left hr.ne' x⟩

theorem mem_normalizedTranslatedCoarseFilling_iff {m k : ℕ} (hk : 1≤k)
    {r : ℝ} (hr : 0<r) (q : Point m) (x : CoordinateSpace m) :
    x∈normalizedTranslatedCoarseFilling r k (integerDilate (k : ℤ) q) ↔
      scaledCoarseCoordinateIndex r k x=q := by
  rw [normalizedTranslatedCoarseFilling,mem_inverseDilation_image hr,
    mem_translatedCoarseFilling_iff hk]
  rfl

theorem normalizedCoarseFilling_disjoint {m k : ℕ} (hk : 1≤k)
    {r : ℝ} (hr : 0<r) {p q : Point m} (hpq : p≠q) :
    Disjoint
      (normalizedTranslatedCoarseFilling r k (integerDilate (k : ℤ) p))
      (normalizedTranslatedCoarseFilling r k (integerDilate (k : ℤ) q)) := by
  apply Set.disjoint_left.mpr
  intro x hxp hxq
  exact hpq (((mem_normalizedTranslatedCoarseFilling_iff hk hr p x).mp hxp).symm.trans
    ((mem_normalizedTranslatedCoarseFilling_iff hk hr q x).mp hxq))

def coarseProfile {m : ℕ} (r : ℝ) (k : ℕ) (Q : Finset (Point m))
    (c : Point m→ℝ) (x : CoordinateSpace m) : ℝ :=
  regionCoefficients Q c (scaledCoarseCoordinateIndex r k x)

theorem coarseProfile_apply {m : ℕ} (r : ℝ) (k : ℕ) (Q : Finset (Point m))
    (c : Point m→ℝ) (x : CoordinateSpace m) :
    coarseProfile r k Q c x=
      if scaledCoarseCoordinateIndex r k x∈Q then c (scaledCoarseCoordinateIndex r k x) else 0 := rfl

theorem coarseProfile_eq_sum {m k : ℕ} (hk : 1≤k) {r : ℝ} (hr : 0<r)
    (Q : Finset (Point m)) (c : Point m→ℝ) :
    coarseProfile r k Q c=
      fun x => ∑q∈Q,
        (normalizedTranslatedCoarseFilling r k (integerDilate (k : ℤ) q)).indicator
          (fun _ : CoordinateSpace m => c q) x := by
  classical
  have h := finiteIndex_indicator_sum (scaledCoarseCoordinateIndex r k)
    (fun q => normalizedTranslatedCoarseFilling r k (integerDilate (k : ℤ) q))
    (fun q x => mem_normalizedTranslatedCoarseFilling_iff hk hr q x)
    Q (fun q => if q∈Q then c q else 0)
    (fun q hq => by simp only [if_neg hq])
  funext x
  calc
    _=(∑q∈Q,
        (normalizedTranslatedCoarseFilling r k (integerDilate (k : ℤ) q)).indicator
          (fun _ : CoordinateSpace m => if q∈Q then c q else 0) x) := congrFun h x
    _=_ := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [if_pos hq]

theorem coarseProfile_mean_eq_actual (r : ℝ) (k : ℕ) (Q : Finset (Point 2))
    (F : Point 2→ℝ) (x : CoordinateSpace 2)
    (hQ : scaledCoarseCoordinateIndex r k x∈Q) :
    coarseProfile r k Q (fun q => L1Perimeter.coarseCellMean F (integerDilate (k : ℤ) q) k) x=
      L1Perimeter.coarseApproximation F k (coordinateTileIndex (coordinateDilation r x)) := by
  rw [coarseProfile_apply,if_pos hQ]
  rfl

theorem coarseProfile_mean_eq_of_wordBall {k R D : ℕ} (hk : 1≤k) (hR : R≤D*k)
    (r : ℝ) (F : Point 2→ℝ) (x : CoordinateSpace 2)
    (hp : coordinateTileIndex (coordinateDilation r x)∈wordBall 2 R) :
    coarseProfile r k (L1Perimeter.integerBox 2 (D+14))
      (fun q => L1Perimeter.coarseCellMean F (integerDilate (k : ℤ) q) k) x=
      L1Perimeter.coarseApproximation F k (coordinateTileIndex (coordinateDilation r x)) := by
  apply coarseProfile_mean_eq_actual
  exact L1Perimeter.coarseQuotient_wordBall_mem_box hk hR _ hp

end
end RicciVerification.HeisenbergCoarseTileIndex

#print axioms RicciVerification.HeisenbergCoarseTileIndex.point_mem_dilated_coarseCell_iff
#print axioms RicciVerification.HeisenbergCoarseTileIndex.coarseCoordinateIndex
#print axioms RicciVerification.HeisenbergCoarseTileIndex.scaledCoarseCoordinateIndex
#print axioms RicciVerification.HeisenbergCoarseTileIndex.mem_translatedCoarseFilling_iff
#print axioms RicciVerification.HeisenbergCoarseTileIndex.mem_inverseDilation_image
#print axioms RicciVerification.HeisenbergCoarseTileIndex.mem_normalizedTranslatedCoarseFilling_iff
#print axioms RicciVerification.HeisenbergCoarseTileIndex.normalizedCoarseFilling_disjoint
#print axioms RicciVerification.HeisenbergCoarseTileIndex.coarseProfile
#print axioms RicciVerification.HeisenbergCoarseTileIndex.coarseProfile_apply
#print axioms RicciVerification.HeisenbergCoarseTileIndex.coarseProfile_eq_sum
#print axioms RicciVerification.HeisenbergCoarseTileIndex.coarseProfile_mean_eq_actual
#print axioms RicciVerification.HeisenbergCoarseTileIndex.coarseProfile_mean_eq_of_wordBall
