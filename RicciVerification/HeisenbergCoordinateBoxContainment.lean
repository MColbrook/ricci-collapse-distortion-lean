module

public import RicciVerification.HeisenbergCoordinateBoxes
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

/-! Ordinary coordinate compact sets and translated boxes have finite box bounds.
This implements a separately credited unexecuted AI draft, with primary
elaboration fixes as recorded. The mathematical_review draft author
participated in upstream product coordinates, actual translations,
coordinate boxes and local-convergence planning and is excluded from
independent complete-body reviews of this implementation. The author ran
no Lean, SSH, native checks, logs or Comparator.

A uniform ordinary product/Pi norm bound is converted to the exact box
coordinate inequalities. A natural H>=1 above that bound also satisfies
H<=H^2, so the central bound has the required square form. Compactness
gives the needed boundedness canonically. Consequently every coordinate
point belongs to some box and the countable boxes cover the whole space.

The actual left and right coordinate translations are the owned
nonsymmetric Heisenberg-coordinate maps, with their already proved
ContDiff polynomial formulas. Their continuity makes each box image
compact. The containing natural K is chosen from m,a,H before any cut,
scale sequence or local-convergence data. A shared K for both translation
images is also obtained by compactness of their union.

All ranks, including m=0, and all natural input radii, including H=0, are
included. These are ordinary coordinate topology/norm bounds. No Euclidean
or CC metric isometry, global cut integrability, cut-family compactness,
phase/halfspace classification or Naor--Young endpoint is asserted.
Canonical normed-group boundedness and finite-Pi/product norm projections
retain Patrick Massot's, Johannes Holzl's, Yael Dillies's and the original
pinned Mathlib contributors' Apache2 attribution. Compact images, finite
unions and Archimedean natural bounds retain their original Mathlib/Lean
attribution through the explicit imports. Owned coordinate geometry and
translations retain their separately recorded source provenance. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set

namespace RicciVerification.HeisenbergCoordinateBoxContainment
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergCoordinateBoxes

theorem norm_le_mem_coordinateBox {m H : ℕ} (hH : 1≤H)
    (x : CoordinateSpace m) (hx : ‖x‖≤(H : ℝ)) :
    x∈coordinateBox m H := by
  have hHR : (1 : ℝ)≤(H : ℝ) := by exact_mod_cast hH
  have hHsq : (H : ℝ)≤(H : ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_left hHR (Nat.cast_nonneg H)
    simpa only [mul_one,pow_two] using h
  have hxx (j : Fin m) : |x.1.1 j|≤‖x‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm x.1.1 j).trans ((norm_fst_le x.1).trans (norm_fst_le x))
  have hxy (j : Fin m) : |x.1.2 j|≤‖x‖ := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm x.1.2 j).trans ((norm_snd_le x.1).trans (norm_fst_le x))
  have hxz : |x.2|≤‖x‖ := by
    simpa only [Real.norm_eq_abs] using norm_snd_le x
  exact (mem_coordinateBox x).mpr
    ⟨fun j => (hxx j).trans hx,fun j => (hxy j).trans hx,(hxz.trans hx).trans hHsq⟩

theorem isBounded_subset_coordinateBox {m : ℕ} {S : Set (CoordinateSpace m)}
    (hS : Bornology.IsBounded S) :
    ∃H : ℕ,1≤H ∧ S⊆coordinateBox m H := by
  obtain ⟨R,hR⟩ := hS.exists_norm_le
  obtain ⟨H,hHlarge⟩ := exists_nat_ge (max R 1)
  have hHreal : (1 : ℝ)≤(H : ℝ) :=
    (le_max_right R 1).trans hHlarge
  have hH : 1≤H := by exact_mod_cast hHreal
  refine ⟨H,hH,?_⟩
  intro x hx
  apply norm_le_mem_coordinateBox hH x
  exact (hR x hx).trans ((le_max_left R 1).trans hHlarge)

theorem isCompact_subset_coordinateBox {m : ℕ} {S : Set (CoordinateSpace m)}
    (hS : IsCompact S) :
    ∃H : ℕ,1≤H ∧ S⊆coordinateBox m H :=
  isBounded_subset_coordinateBox hS.isBounded

theorem exists_coordinateBox_mem {m : ℕ} (x : CoordinateSpace m) :
    ∃H : ℕ,1≤H ∧ x∈coordinateBox m H := by
  obtain ⟨H,hH,hsub⟩ :=
    isCompact_subset_coordinateBox (S:=({x} : Set (CoordinateSpace m))) isCompact_singleton
  exact ⟨H,hH,hsub (by simp)⟩

theorem iUnion_coordinateBox_eq_univ (m : ℕ) :
    (⋃H : ℕ,coordinateBox m H)=Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨H,_hH,hx⟩ := exists_coordinateBox_mem x
    exact Set.mem_iUnion.mpr ⟨H,hx⟩

/-- The output bound depends on the fixed continuous map and input box only. -/
theorem continuous_image_coordinateBox_subset {m n : ℕ}
    (f : CoordinateSpace m→CoordinateSpace n) (hf : Continuous f) (H : ℕ) :
    ∃K : ℕ,1≤K ∧ f '' coordinateBox m H⊆coordinateBox n K :=
  isCompact_subset_coordinateBox ((isCompact_coordinateBox m H).image hf)

theorem coordinateLeftTranslation_box_subset {m : ℕ}
    (a : CoordinateSpace m) (H : ℕ) :
    ∃K : ℕ,1≤K ∧
      coordinateLeftTranslation a '' coordinateBox m H⊆coordinateBox m K :=
  continuous_image_coordinateBox_subset (coordinateLeftTranslation a)
    (contDiff_coordinateLeftTranslation a).continuous H

theorem coordinateRightTranslation_box_subset {m : ℕ}
    (a : CoordinateSpace m) (H : ℕ) :
    ∃K : ℕ,1≤K ∧
      coordinateRightTranslation a '' coordinateBox m H⊆coordinateBox m K :=
  continuous_image_coordinateBox_subset (coordinateRightTranslation a)
    (contDiff_coordinateRightTranslation a).continuous H

/-- One K works for both actual translations, before any cut or sequence is given. -/
theorem coordinateTranslations_box_subset {m : ℕ}
    (a : CoordinateSpace m) (H : ℕ) :
    ∃K : ℕ,1≤K ∧
      (coordinateLeftTranslation a '' coordinateBox m H⊆coordinateBox m K) ∧
      (coordinateRightTranslation a '' coordinateBox m H⊆coordinateBox m K) := by
  have hleft := (isCompact_coordinateBox m H).image
    (contDiff_coordinateLeftTranslation a).continuous
  have hright := (isCompact_coordinateBox m H).image
    (contDiff_coordinateRightTranslation a).continuous
  obtain ⟨K,hK,hsub⟩ := isCompact_subset_coordinateBox (hleft.union hright)
  exact ⟨K,hK,fun _ hx => hsub (Or.inl hx),fun _ hx => hsub (Or.inr hx)⟩

end
end RicciVerification.HeisenbergCoordinateBoxContainment

#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.norm_le_mem_coordinateBox
#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.isBounded_subset_coordinateBox
#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.isCompact_subset_coordinateBox
#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.exists_coordinateBox_mem
#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.iUnion_coordinateBox_eq_univ
#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.continuous_image_coordinateBox_subset
#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.coordinateLeftTranslation_box_subset
#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.coordinateRightTranslation_box_subset
#print axioms RicciVerification.HeisenbergCoordinateBoxContainment.coordinateTranslations_box_subset