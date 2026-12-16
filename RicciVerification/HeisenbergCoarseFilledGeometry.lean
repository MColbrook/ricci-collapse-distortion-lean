module

public import RicciVerification.HeisenbergFilledCuts
public import RicciVerification.LatticeCoarseRepresentatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exact ordered LEFT coarse-cell filling and its central boundary layer.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream coordinate tiles, finite representatives, dilation
and continuum planning, and is excluded from independent complete-body
reviews of this implementation. The author ran no Lean, SSH, native checks,
logs or Comparator.

The actual signed lattice tile index determines membership. Int.floor
bounds and uniqueness retain Mario Carneiro's, Kevin Kappelmann's, Floris
van Doorn's and the original pinned Mathlib contributors' Apache2 attribution.
The positive-scale image formula uses the actual coordinateDilation, not
a proposed identification of a filled cell with a dilated real box.

Every rank m, including zero, is included. The exact fiber interval is
z - sum floor(x_j)*(y_j-floor(y_j)) in [0,k^2). On the horizontal box the
shear is nonnegative and at most m*k. The symmetric difference is therefore
contained in two explicit horizontal-product slabs. The slabs need not be
disjoint; no such assumption is made. The image membership theorem and
boundary containment use k >= 1. No equality at scale zero is asserted.
No global algebraic-point topology/measure instance, CC identification,
coherent nesting, compactness or monotone classification is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set MeasureTheory MeasureTheory.Measure
open scoped BigOperators symmDiff

namespace RicciVerification.HeisenbergCoarseFilling
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateDilation
open HeisenbergUnitTiles HeisenbergFilledCuts

def vectorBox (m k : ℕ) : Set (CoordinateVector m) :=
  Set.pi univ (fun _ : Fin m => Ico (0 : ℝ) (k : ℝ))

def horizontalBox (m k : ℕ) : Set (HorizontalSpace m) :=
  vectorBox m k ×ˢ vectorBox m k

/-- The actual LEFT unit-tile correction, with no symmetric-coordinate substitution. -/
def coarseShear {m : ℕ} (h : HorizontalSpace m) : ℝ :=
  ∑ j,(Int.floor (h.1 j) : ℝ)*(h.2 j-(Int.floor (h.2 j) : ℝ))

def filledCoarseCell (m k : ℕ) : Set (CoordinateSpace m) :=
  filledCut (Lattice.coarseRepresentatives m k)

def dilatedUnitBox (m k : ℕ) : Set (CoordinateSpace m) :=
  coordinateDilation (k : ℝ) '' coordinateUnitBox m

def boundarySlabs (m k : ℕ) : Set (CoordinateSpace m) :=
  (horizontalBox m k ×ˢ Ico (0 : ℝ) ((m : ℝ)*(k : ℝ))) ∪
    (horizontalBox m k ×ˢ
      Ico ((k : ℝ)^2) ((k : ℝ)^2+(m : ℝ)*(k : ℝ)))

theorem mem_horizontalBox {m k : ℕ} (h : HorizontalSpace m) :
    h∈horizontalBox m k ↔
      (∀j,0≤h.1 j ∧ h.1 j<(k : ℝ)) ∧
        (∀j,0≤h.2 j ∧ h.2 j<(k : ℝ)) := by
  simp only [horizontalBox,vectorBox,Set.mem_prod,Set.mem_pi,
    Set.mem_univ,forall_const,Set.mem_Ico]

theorem floor_nat_range_iff (a : ℝ) (K : ℕ) :
    (0≤Int.floor a ∧ Int.floor a<(K : ℤ)) ↔
      a∈Ico (0 : ℝ) (K : ℝ) := by
  simp only [Set.mem_Ico,Int.floor_nonneg,Int.floor_lt,Int.cast_natCast]

/-- Exact actual coarse-code membership, including both closed lower faces
and the strict upper central and horizontal faces. -/
theorem mem_filledCoarseCell {m k : ℕ} (c : CoordinateSpace m) :
    c∈filledCoarseCell m k ↔
      c.1∈horizontalBox m k ∧
        c.2-coarseShear c.1∈Ico (0 : ℝ) ((k : ℝ)^2) := by
  rw [filledCoarseCell,mem_filledCut,Lattice.mem_coarseRepresentatives,
    mem_horizontalBox]
  change
    ((∀j,0≤Int.floor (c.1.1 j) ∧ Int.floor (c.1.1 j)<(k : ℤ)) ∧
      (∀j,0≤Int.floor (c.1.2 j) ∧ Int.floor (c.1.2 j)<(k : ℤ)) ∧
      0≤Int.floor (c.2-coarseShear c.1) ∧
        Int.floor (c.2-coarseShear c.1)<(k : ℤ)*(k : ℤ)) ↔
    ((∀j,0≤c.1.1 j ∧ c.1.1 j<(k : ℝ)) ∧
      (∀j,0≤c.1.2 j ∧ c.1.2 j<(k : ℝ))) ∧
        c.2-coarseShear c.1∈Ico (0 : ℝ) ((k : ℝ)^2)
  have hz :
      (0≤Int.floor (c.2-coarseShear c.1) ∧
        Int.floor (c.2-coarseShear c.1)<(k : ℤ)*(k : ℤ)) ↔
      c.2-coarseShear c.1∈Ico (0 : ℝ) ((k : ℝ)^2) := by
    simpa only [Nat.cast_mul,pow_two] using
      floor_nat_range_iff (c.2-coarseShear c.1) (k*k)
  constructor
  · intro hc
    exact ⟨⟨fun j => (floor_nat_range_iff (c.1.1 j) k).mp (hc.1 j),
      fun j => (floor_nat_range_iff (c.1.2 j) k).mp (hc.2.1 j)⟩,
      hz.mp ⟨hc.2.2.1,hc.2.2.2⟩⟩
  · rintro ⟨⟨hx,hy⟩,hz'⟩
    have hc := hz.mpr hz'
    exact ⟨fun j => (floor_nat_range_iff (c.1.1 j) k).mpr (hx j),
      fun j => (floor_nat_range_iff (c.1.2 j) k).mpr (hy j),hc.1,hc.2⟩

theorem coarseShear_bounds {m k : ℕ} {h : HorizontalSpace m}
    (hh : h∈horizontalBox m k) :
    0≤coarseShear h ∧ coarseShear h≤(m : ℝ)*(k : ℝ) := by
  have hb := (mem_horizontalBox h).mp hh
  have hx0 (j : Fin m) : 0≤(Int.floor (h.1 j) : ℝ) := by
    exact_mod_cast (Int.floor_nonneg.mpr (hb.1 j).1)
  have hxk (j : Fin m) : (Int.floor (h.1 j) : ℝ)≤(k : ℝ) :=
    (Int.floor_le (h.1 j)).trans (hb.1 j).2.le
  have hf (j : Fin m) := sub_floor_unit_bounds (h.2 j)
  have hterm0 (j : Fin m) :
      0≤(Int.floor (h.1 j) : ℝ)*(h.2 j-(Int.floor (h.2 j) : ℝ)) :=
    mul_nonneg (hx0 j) (hf j).1
  have htermk (j : Fin m) :
      (Int.floor (h.1 j) : ℝ)*(h.2 j-(Int.floor (h.2 j) : ℝ))≤(k : ℝ) := by
    calc
      _≤(Int.floor (h.1 j) : ℝ)*1 :=
        mul_le_mul_of_nonneg_left (hf j).2.le (hx0 j)
      _=(Int.floor (h.1 j) : ℝ) := mul_one _
      _≤(k : ℝ) := hxk j
  constructor
  · exact Finset.sum_nonneg (fun j _ => hterm0 j)
  · calc
      coarseShear h≤∑ _j : Fin m,(k : ℝ) :=
        Finset.sum_le_sum (fun j _ => htermk j)
      _=(m : ℝ)*(k : ℝ) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Positive natural-scale image membership is proved from the actual image
and explicit inverse coordinates. No zero-scale equivalence is used. -/
theorem mem_dilatedUnitBox {m k : ℕ} (hk : 1≤k) (c : CoordinateSpace m) :
    c∈dilatedUnitBox m k ↔
      c.1∈horizontalBox m k ∧ c.2∈Ico (0 : ℝ) ((k : ℝ)^2) := by
  have hkR : (0 : ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hk2 : (0 : ℝ)<(k : ℝ)^2 := pow_pos hkR 2
  change c∈coordinateDilation (k : ℝ) '' coordinateUnitBox m ↔ _
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hb := (mem_coordinateUnitBox u).mp hu
    rw [mem_horizontalBox]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro j
      change 0≤(k : ℝ)*u.1.1 j ∧ (k : ℝ)*u.1.1 j<(k : ℝ)
      exact ⟨mul_nonneg hkR.le (hb.1 j).1,
        by simpa only [mul_one] using mul_lt_mul_of_pos_left (hb.1 j).2 hkR⟩
    · intro j
      change 0≤(k : ℝ)*u.1.2 j ∧ (k : ℝ)*u.1.2 j<(k : ℝ)
      exact ⟨mul_nonneg hkR.le (hb.2.1 j).1,
        by simpa only [mul_one] using mul_lt_mul_of_pos_left (hb.2.1 j).2 hkR⟩
    · change 0≤(k : ℝ)^2*u.2
      exact mul_nonneg hk2.le hb.2.2.1
    · change (k : ℝ)^2*u.2<(k : ℝ)^2
      simpa only [mul_one] using mul_lt_mul_of_pos_left hb.2.2.2 hk2
  · rintro ⟨hh,hz⟩
    have hb := (mem_horizontalBox c.1).mp hh
    let u : CoordinateSpace m :=
      ((fun j => c.1.1 j/(k : ℝ),fun j => c.1.2 j/(k : ℝ)),
        c.2/(k : ℝ)^2)
    refine ⟨u,(mem_coordinateUnitBox u).mpr ?_,?_⟩
    · refine ⟨?_,?_,?_,?_⟩
      · intro j
        change 0≤c.1.1 j/(k : ℝ) ∧ c.1.1 j/(k : ℝ)<1
        refine ⟨div_nonneg (hb.1 j).1 hkR.le,?_⟩
        apply (div_lt_iff₀ hkR).mpr
        simpa only [one_mul] using (hb.1 j).2
      · intro j
        change 0≤c.1.2 j/(k : ℝ) ∧ c.1.2 j/(k : ℝ)<1
        refine ⟨div_nonneg (hb.2 j).1 hkR.le,?_⟩
        apply (div_lt_iff₀ hkR).mpr
        simpa only [one_mul] using (hb.2 j).2
      · change 0≤c.2/(k : ℝ)^2
        exact div_nonneg hz.1 hk2.le
      · change c.2/(k : ℝ)^2<1
        apply (div_lt_iff₀ hk2).mpr
        simpa only [one_mul] using hz.2
    · apply Prod.ext
      · apply Prod.ext
        · funext j
          change (k : ℝ)*(c.1.1 j/(k : ℝ))=c.1.1 j
          field_simp [hkR.ne'] <;> ring
        · funext j
          change (k : ℝ)*(c.1.2 j/(k : ℝ))=c.1.2 j
          field_simp [hkR.ne'] <;> ring
      · change (k : ℝ)^2*(c.2/(k : ℝ)^2)=c.2
        field_simp [hkR.ne'] <;> ring

/-- Only containment in the union is needed; the two slabs may overlap. -/
theorem filledCoarseCell_symmDiff_subset_boundarySlabs {m k : ℕ} (hk : 1≤k) :
    filledCoarseCell m k ∆ dilatedUnitBox m k ⊆ boundarySlabs m k := by
  intro c hc
  rcases Set.mem_symmDiff.mp hc with ⟨hf,hnd⟩ | ⟨hd,hnf⟩
  · have hf' := (mem_filledCoarseCell c).mp hf
    have hs := coarseShear_bounds hf'.1
    have hcz0 : 0≤c.2 := by linarith only [hf'.2.1,hs.1]
    have hnot : c.2∉Ico (0 : ℝ) ((k : ℝ)^2) := by
      intro hz
      exact hnd ((mem_dilatedUnitBox hk c).mpr ⟨hf'.1,hz⟩)
    have hczk : (k : ℝ)^2≤c.2 := by
      by_contra h
      exact hnot ⟨hcz0,lt_of_not_ge h⟩
    exact Or.inr ⟨hf'.1,hczk,by linarith only [hf'.2.2,hs.2]⟩
  · have hd' := (mem_dilatedUnitBox hk c).mp hd
    have hs := coarseShear_bounds hd'.1
    have hczh : c.2<coarseShear c.1 := by
      by_contra h
      apply hnf
      apply (mem_filledCoarseCell c).mpr
      refine ⟨hd'.1,sub_nonneg.mpr (not_lt.mp h),?_⟩
      linarith only [hd'.2.2,hs.1]
    exact Or.inl ⟨hd'.1,hd'.2.1,by linarith only [hczh,hs.2]⟩

end
end RicciVerification.HeisenbergCoarseFilling

#print axioms RicciVerification.HeisenbergCoarseFilling.vectorBox
#print axioms RicciVerification.HeisenbergCoarseFilling.horizontalBox
#print axioms RicciVerification.HeisenbergCoarseFilling.coarseShear
#print axioms RicciVerification.HeisenbergCoarseFilling.filledCoarseCell
#print axioms RicciVerification.HeisenbergCoarseFilling.dilatedUnitBox
#print axioms RicciVerification.HeisenbergCoarseFilling.boundarySlabs
#print axioms RicciVerification.HeisenbergCoarseFilling.mem_horizontalBox
#print axioms RicciVerification.HeisenbergCoarseFilling.floor_nat_range_iff
#print axioms RicciVerification.HeisenbergCoarseFilling.mem_filledCoarseCell
#print axioms RicciVerification.HeisenbergCoarseFilling.coarseShear_bounds
#print axioms RicciVerification.HeisenbergCoarseFilling.mem_dilatedUnitBox
#print axioms RicciVerification.HeisenbergCoarseFilling.filledCoarseCell_symmDiff_subset_boundarySlabs