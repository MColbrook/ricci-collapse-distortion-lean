module

public import RicciVerification.HeisenbergSymplecticLift
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual symplectic extension of a prescribed H5 horizontal pair

SPDX-License-Identifier: Apache-2.0

Author: Codex AI agent lean_reuse_review. This is an exclusively authorized NEW
unexecuted source draft. The author previously contributed source/reuse reviews,
CK contact/incidence research and the separately credited transverse, incidence,
local-band, planar-band and given-symplectic-lift drafts. The author is excluded
from independent complete-body review and independent derivation credit for this
module. No Lean, native command, SSH, native log, helper, kernel or Comparator
was executed by the author. Primary elaboration fixes/checks are separate.

The actual owned form is
  alternatingPairing a b = sum_i (a.x_i*b.y_i - a.y_i*b.x_i).
In particular its value on canonicalX 0, canonicalY 0 is +1. Tau Ceti's
Matrix.J convention has B(b(inr i),b(inl i))=+1. We therefore use the SWAPPED
standard basis (inl i -> canonicalY i, inr i -> canonicalX i), and extend the
prescribed hyperbolic pair e=v, f=u when alternatingPairing u v=1. The actual
basis equivalence then sends canonicalX 0 to u and canonicalY 0 to v. Its
inverse is the genuine inverse of the basis equivalence; continuity in both
directions follows from finite dimension.

Canonical mathematical reuse is from the ACTUAL pinned
  TauCeti/LinearAlgebra/BilinearForm/SymplecticBasis.lean
at TauCeti c7c4564a2d2b8569c6b0b754ab2de02515355909.
The inspected source SHA256 is
  9dd5868254463d91b47cfdf36920cce6866d9a0a60df07889f7bd68be5761e3f.
Its original notice is Copyright (c) 2026 The Tau Ceti contributors,
Released under Apache 2.0 license, Authors: The Tau Ceti contributors.
The exact reused proved interfaces are:
* LinearMap.BilinForm.nondegenerate_of_toMatrix_eq_J;
* LinearMap.BilinForm.IsAlt.restrict_nondegenerate_orthogonal_span_pair;
* LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J;
* LinearMap.BilinForm.IsAlt.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair.
The last theorem adjoins the GIVEN pair to the proved symplectic basis of its
orthogonal complement; complement/frame existence is not a hypothesis here.
The actual supplied proof uses linear independence, orthogonal decomposition,
basis construction and dimension induction, not native_decide or an added axiom.
This bounded source inspection is not a full transitive axiom audit. The exact
The #print axioms requests below allow the primary checker to inspect dependencies.
Tau Ceti credits Artin, Geometric Algebra (1957), Theorem 3.7, and Lang, Algebra,
revised 3rd ed. (2002), Chapter XV, Theorem 8.1.

Mathlib basis products retain Johannes Hoelzl, Mario Carneiro and Alexander
Bentkamp's 2017 Apache 2.0 attribution. Bilinear-form comparison retains Andreas
Swerdlow and Kexing Ying's 2018 attribution. Matrix.J retains Matej Penciak,
Moritz Doll, Fabien Clery, Seed Prover and Huanyu Zheng's 2022 attribution.
Finite-dimensional continuity retains Sebastien Gouezel and Anatole Dedecker's
2022 attribution. All original pinned Lean/Mathlib/Tau Ceti notices remain in
their sources. Owned form/lift reuse retains the earlier credited AI draft and
primary elaboration provenance in HeisenbergSymmetricCoordinates and
HeisenbergSymplecticLift.

Only the actual rank-two horizontal space (real dimension four) is asserted
here. For an arbitrary nonzero pairing, the second vector is EXPLICITLY
normalized by its inverse pairing. The final theorem also recovers the original
second vector from the correspondingly scaled canonical vector. No arbitrary
plane is assumed to come with a symplectic frame. This proves the frame supplier;
it does not itself prove coset disintegration, phase classification, a metric
isometry, or Naor--Young.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
open Module Set
open LinearMap (BilinForm)

namespace RicciVerification.HeisenbergSymplecticFrame
noncomputable section
open HeisenbergCoordinateMeasure HeisenbergSymmetricCoordinates HeisenbergSymplecticLift

/-- The actual first-factor coordinate vector, with no basis sign convention hidden. -/
def canonicalX (i : Fin 2) : HorizontalSpace 2 := (Pi.single i 1,0)

/-- The actual second-factor coordinate vector. -/
def canonicalY (i : Fin 2) : HorizontalSpace 2 := (0,Pi.single i 1)

theorem canonicalX_zero_canonicalY_zero_pairing :
    alternatingPairing (canonicalX 0) (canonicalY 0)=1 := by
  norm_num [canonicalX,canonicalY,alternatingPairing,Fin.sum_univ_two]

/-- The owned alternatingPairing, packaged as an actual real bilinear form. -/
def horizontalAlternatingForm : BilinForm ℝ (HorizontalSpace 2) where
  toFun a :=
    { toFun := fun b => alternatingPairing a b
      map_add' := by
        intro b c
        simp [alternatingPairing,Fin.sum_univ_two] <;> ring
      map_smul' := by
        intro t b
        change alternatingPairing a (t • b)=t*alternatingPairing a b
        exact alternatingPairing_smul_right t a b }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro c
    change alternatingPairing (a+b) c=alternatingPairing a c+alternatingPairing b c
    simp [alternatingPairing,Fin.sum_univ_two] <;> ring
  map_smul' := by
    intro t a
    apply LinearMap.ext
    intro b
    change alternatingPairing (t • a) b=t*alternatingPairing a b
    simp [alternatingPairing,Fin.sum_univ_two] <;> ring

theorem horizontalAlternatingForm_apply (a b : HorizontalSpace 2) :
    horizontalAlternatingForm a b=alternatingPairing a b := rfl

theorem horizontalAlternatingForm_isAlt : horizontalAlternatingForm.IsAlt := by
  intro a
  change alternatingPairing a a=0
  simp [alternatingPairing,Fin.sum_univ_two] <;> ring

/-- Swap the two product factors to match the canonical Matrix.J convention. -/
def standardSymplecticBasis : Basis (Fin 2 ⊕ Fin 2) ℝ (HorizontalSpace 2) :=
  ((Pi.basisFun ℝ (Fin 2)).prod (Pi.basisFun ℝ (Fin 2))).map
    (LinearEquiv.prodComm ℝ (CoordinateVector 2) (CoordinateVector 2))

theorem standardSymplecticBasis_inl (i : Fin 2) :
    standardSymplecticBasis (Sum.inl i)=canonicalY i := by
  simp [standardSymplecticBasis,Module.Basis.prod_apply,canonicalY]

theorem standardSymplecticBasis_inr (i : Fin 2) :
    standardSymplecticBasis (Sum.inr i)=canonicalX i := by
  simp [standardSymplecticBasis,Module.Basis.prod_apply,canonicalX]

/-- This computation checks the full Gram matrix, including both cross signs. -/
theorem standardSymplecticBasis_gram (i j : Fin 2 ⊕ Fin 2) :
    horizontalAlternatingForm (standardSymplecticBasis i) (standardSymplecticBasis j)=
      Matrix.J (Fin 2) ℝ i j := by
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [horizontalAlternatingForm_apply,standardSymplecticBasis_inl,
      standardSymplecticBasis_inr,canonicalX,canonicalY,alternatingPairing,
      Fin.sum_univ_two,Matrix.J,Matrix.fromBlocks,Matrix.one_apply]

theorem standardSymplecticBasis_toMatrix :
    LinearMap.BilinForm.toMatrix standardSymplecticBasis horizontalAlternatingForm=
      Matrix.J (Fin 2) ℝ := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  exact standardSymplecticBasis_gram i j

theorem horizontalAlternatingForm_nondegenerate :
    horizontalAlternatingForm.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_of_toMatrix_eq_J standardSymplecticBasis_toMatrix

theorem horizontalSpace_two_finrank : Module.finrank ℝ (HorizontalSpace 2)=4 := by
  norm_num [HorizontalSpace,CoordinateVector,Module.finrank_prod,Module.finrank_pi]

/-- Extend the actual prescribed pair; the entire complement is supplied by the
canonical nondegenerate alternating-form theorem, not by a caller premise. -/
theorem exists_adapted_symplectic_basis (u v : HorizontalSpace 2)
    (h : alternatingPairing u v=1) :
    ∃b : Basis (Fin 2 ⊕ Fin 2) ℝ (HorizontalSpace 2),
      (∀i j,horizontalAlternatingForm (b i) (b j)=Matrix.J (Fin 2) ℝ i j) ∧
        b (Sum.inl 0)=v ∧ b (Sum.inr 0)=u := by
  let Z : Submodule ℝ (HorizontalSpace 2) :=
    horizontalAlternatingForm.orthogonal (Submodule.span ℝ {v,u})
  have hfe : horizontalAlternatingForm u v=1 := h
  have hZ : (horizontalAlternatingForm.restrict Z).IsAlt := by
    intro z
    change horizontalAlternatingForm (z : HorizontalSpace 2) (z : HorizontalSpace 2)=0
    exact horizontalAlternatingForm_isAlt.self_eq_zero _
  have hndZ : (horizontalAlternatingForm.restrict Z).Nondegenerate :=
    horizontalAlternatingForm_isAlt.restrict_nondegenerate_orthogonal_span_pair
      hfe horizontalAlternatingForm_nondegenerate
  obtain ⟨n,c,hc⟩ := hZ.exists_basis_toMatrix_eq_J hndZ
  have hc' : ∀i j,horizontalAlternatingForm (c i) (c j)=Matrix.J (Fin n) ℝ i j := by
    intro i j
    rw [←hc,LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply]
  obtain ⟨b,hb,hbd⟩ :=
    horizontalAlternatingForm_isAlt.exists_basis_apply_eq_J_of_basis_orthogonal_span_pair
      hfe c hc'
  have hn : n=1 := by
    have hd := Module.finrank_eq_card_basis b
    rw [horizontalSpace_two_finrank] at hd
    simp only [Fintype.card_sum,Fintype.card_fin] at hd
    omega
  subst n
  refine ⟨b,hb,?_,?_⟩
  · rw [hbd,Sum.elim_inl,Fin.cons_zero]
  · rw [hbd,Sum.elim_inr,Fin.cons_zero]

/-- Equal full Gram matrices give preservation of the actual owned form on ALL
vectors, by bilinear-form extensionality on the actual standard basis. -/
theorem basisEquiv_preservesAlternating
    (b : Basis (Fin 2 ⊕ Fin 2) ℝ (HorizontalSpace 2))
    (hb : ∀i j,horizontalAlternatingForm (b i) (b j)=Matrix.J (Fin 2) ℝ i j) :
    PreservesAlternating
      (standardSymplecticBasis.equiv b (Equiv.refl (Fin 2 ⊕ Fin 2))).toContinuousLinearEquiv := by
  let e := standardSymplecticBasis.equiv b (Equiv.refl (Fin 2 ⊕ Fin 2))
  have heq : horizontalAlternatingForm.comp e.toLinearMap e.toLinearMap=
      horizontalAlternatingForm := by
    apply LinearMap.BilinForm.ext_basis standardSymplecticBasis
    intro i j
    change horizontalAlternatingForm (e (standardSymplecticBasis i))
      (e (standardSymplecticBasis j))=
        horizontalAlternatingForm (standardSymplecticBasis i) (standardSymplecticBasis j)
    simp only [e,Module.Basis.equiv_apply,Equiv.refl_apply]
    rw [hb,standardSymplecticBasis_gram]
  intro x y
  change horizontalAlternatingForm (e x) (e y)=horizontalAlternatingForm x y
  exact congrArg (fun F : BilinForm ℝ (HorizontalSpace 2) => F x y) heq

/-- An ACTUAL continuous linear equivalence extending any unit-pairing pair. -/
theorem exists_symplectic_frame (u v : HorizontalSpace 2)
    (h : alternatingPairing u v=1) :
    ∃A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2,
      PreservesAlternating A ∧ A (canonicalX 0)=u ∧ A (canonicalY 0)=v := by
  obtain ⟨b,hb,hbl,hbr⟩ := exists_adapted_symplectic_basis u v h
  let e := standardSymplecticBasis.equiv b (Equiv.refl (Fin 2 ⊕ Fin 2))
  refine ⟨e.toContinuousLinearEquiv,basisEquiv_preservesAlternating b hb,?_,?_⟩
  · change (standardSymplecticBasis.equiv b (Equiv.refl (Fin 2 ⊕ Fin 2))) (canonicalX 0)=u
    rw [←standardSymplecticBasis_inr (0 : Fin 2)]
    simpa only [Module.Basis.equiv_apply,Equiv.refl_apply] using hbr
  · change (standardSymplecticBasis.equiv b (Equiv.refl (Fin 2 ⊕ Fin 2))) (canonicalY 0)=v
    rw [←standardSymplecticBasis_inl (0 : Fin 2)]
    simpa only [Module.Basis.equiv_apply,Equiv.refl_apply] using hbl

/-- A chosen actual frame, selected from the proved existence theorem. -/
def symplecticFrame (u v : HorizontalSpace 2) (h : alternatingPairing u v=1) :
    HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2 :=
  Classical.choose (exists_symplectic_frame u v h)

theorem symplecticFrame_properties (u v : HorizontalSpace 2)
    (h : alternatingPairing u v=1) :
    PreservesAlternating (symplecticFrame u v h) ∧
      symplecticFrame u v h (canonicalX 0)=u ∧
      symplecticFrame u v h (canonicalY 0)=v :=
  Classical.choose_spec (exists_symplectic_frame u v h)

theorem symplecticFrame_first_plane (u v : HorizontalSpace 2)
    (h : alternatingPairing u v=1) (s t : ℝ) :
    symplecticFrame u v h (s • canonicalX 0+t • canonicalY 0)=s • u+t • v := by
  rw [map_add,map_smul,map_smul,
    (symplecticFrame_properties u v h).2.1,(symplecticFrame_properties u v h).2.2]

/-- No sign/positivity assumption is needed: inverse pairing normalizes either sign. -/
def normalizedPartner (u v : HorizontalSpace 2) : HorizontalSpace 2 :=
  (alternatingPairing u v)⁻¹ • v

theorem normalizedPartner_pairing (u v : HorizontalSpace 2)
    (h : alternatingPairing u v≠0) :
    alternatingPairing u (normalizedPartner u v)=1 := by
  unfold normalizedPartner
  rw [alternatingPairing_smul_right,inv_mul_cancel₀ h]

/-- Every nonisotropic ordered pair has an actual normalized symplectic frame.
The last equality states precisely how the ORIGINAL unnormalized v is recovered. -/
theorem exists_symplectic_frame_of_pairing_ne_zero (u v : HorizontalSpace 2)
    (h : alternatingPairing u v≠0) :
    ∃A : HorizontalSpace 2 ≃L[ℝ] HorizontalSpace 2,
      PreservesAlternating A ∧ A (canonicalX 0)=u ∧
        A (canonicalY 0)=(alternatingPairing u v)⁻¹ • v ∧
        A (alternatingPairing u v • canonicalY 0)=v := by
  obtain ⟨A,hA,hX,hY⟩ :=
    exists_symplectic_frame u (normalizedPartner u v) (normalizedPartner_pairing u v h)
  refine ⟨A,hA,hX,hY,?_⟩
  rw [map_smul,hY]
  unfold normalizedPartner
  rw [smul_smul,mul_inv_cancel₀ h,one_smul]

end
end RicciVerification.HeisenbergSymplecticFrame
end

#print axioms RicciVerification.HeisenbergSymplecticFrame.canonicalX
#print axioms RicciVerification.HeisenbergSymplecticFrame.canonicalY
#print axioms RicciVerification.HeisenbergSymplecticFrame.canonicalX_zero_canonicalY_zero_pairing
#print axioms RicciVerification.HeisenbergSymplecticFrame.horizontalAlternatingForm
#print axioms RicciVerification.HeisenbergSymplecticFrame.horizontalAlternatingForm_apply
#print axioms RicciVerification.HeisenbergSymplecticFrame.horizontalAlternatingForm_isAlt
#print axioms RicciVerification.HeisenbergSymplecticFrame.standardSymplecticBasis
#print axioms RicciVerification.HeisenbergSymplecticFrame.standardSymplecticBasis_inl
#print axioms RicciVerification.HeisenbergSymplecticFrame.standardSymplecticBasis_inr
#print axioms RicciVerification.HeisenbergSymplecticFrame.standardSymplecticBasis_gram
#print axioms RicciVerification.HeisenbergSymplecticFrame.standardSymplecticBasis_toMatrix
#print axioms RicciVerification.HeisenbergSymplecticFrame.horizontalAlternatingForm_nondegenerate
#print axioms RicciVerification.HeisenbergSymplecticFrame.horizontalSpace_two_finrank
#print axioms RicciVerification.HeisenbergSymplecticFrame.exists_adapted_symplectic_basis
#print axioms RicciVerification.HeisenbergSymplecticFrame.basisEquiv_preservesAlternating
#print axioms RicciVerification.HeisenbergSymplecticFrame.exists_symplectic_frame
#print axioms RicciVerification.HeisenbergSymplecticFrame.symplecticFrame
#print axioms RicciVerification.HeisenbergSymplecticFrame.symplecticFrame_properties
#print axioms RicciVerification.HeisenbergSymplecticFrame.symplecticFrame_first_plane
#print axioms RicciVerification.HeisenbergSymplecticFrame.normalizedPartner
#print axioms RicciVerification.HeisenbergSymplecticFrame.normalizedPartner_pairing
#print axioms RicciVerification.HeisenbergSymplecticFrame.exists_symplectic_frame_of_pairing_ne_zero

