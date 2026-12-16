module

public import RicciVerification.L1CutLocalizationPerimeter
public import RicciVerification.L1BoxRadius
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Stability of actual finite vertical bands under a local cut modification.

Author: Codex AI agent lean_reuse_review, exclusively authorized to author this
NEW unexecuted module. The author previously participated in read-only source,
reuse and proof reviews, the CK incidence strategy, and the separately credited
TransverseFamiliesIntersection and H3TransverseIncidenceIntersection drafts.
The author is excluded from independent body review of all three authored
modules. No Lean, native command, SSH, native log, kernel or Comparator was
executed by the author for this draft; primary elaboration fixes and checks
must be recorded separately.

For actual finite cuts A,B and a finite edge-start set T, suppose that T and
every relevant right translate of T are contained in the finite set U.
The error is the ACTUAL number e = card((A symmetricDifference B) inter U).
Boolean edge algebra bounds the change of the actual rightLocalCutPerimeter
by 2e: the start errors and the endpoint errors are each bounded by e, using
the injectivity of right multiplication. Squaring and the canonical exact
inverse-square tail give the weighted band bound 8e^2/(L+1).

The statements allow L=0, K<=L, empty cuts/regions and e=0. They do not assume
a finite ambient group, commutativity, cut regularity, a corona decomposition,
a vertical-perimeter inequality, or vanishing of the actual modification error.
In particular, the lower-band denominator is retained. There is no assertion
that every fine band becomes small under one local modification.

The source specialization uses the actual asymmetric Heisenberg multiplication
and the literal integerBox membership supplier. Right multiplication by
central(k) leaves x,y unchanged and adds k to z. For 0<=k<=r^2 it therefore
sends integerBox(r) into integerBox(2r), including r=0 and every source rank.
Left translation preserves the exact order a*(q*central(k)). The resulting
box-band theorem supplies the requested H5 specialization, without replacing
the actual finite sets or inventing a global containment.

Owned reuse: cutIndicator and rightLocalCutPerimeter are the actual definitions
from L1DiscreteCoarea/L1CutLocalizationPerimeter; integerBox, its exact membership,
and translated monotonicity/membership come from L1IntegerBoxes/L1BoxRadius.
The Boolean finite-sum argument is authored here, informed by the already
credited finite-cut algebra in L1CutVerticalVector. The inverse-square estimate
is reused directly from Mathlib.Analysis.PSeries.sum_Ioo_inv_sq_le, retaining
Yury Kudryashov's 2020 Apache 2.0 notice. Finite-sum reindexing, Boolean sums and
absolute-sum bounds retain Johannes Hoelzl's 2017 Apache 2.0 notices in the
canonical Group/Finset, Ring/Finset and Order/BigOperators sources.
These bounds are an ingredient for preserving fixed macroscopic bands in the
NY compactness argument; they do not close Naor--Young or the paper.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option Elab.async false
open Finset
open scoped Pointwise symmDiff BigOperators

namespace RicciVerification.L1Perimeter
noncomputable section

section LocalModification
variable {G : Type*} [Group G] [DecidableEq G]

theorem sum_cutIndicator_eq_inter_card (D U : Finset G) :
    (∑ x ∈ U,cutIndicator D x)=((D∩U).card : ℝ) := by
  have hfilter : U.filter (fun x => x∈D)=D∩U := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_inter]
    exact and_comm
  simp only [cutIndicator,Finset.sum_boole,hfilter]

theorem sum_cutIndicator_le_inter_card (D T U : Finset G) (hTU : T⊆U) :
    (∑ x ∈ T,cutIndicator D x)≤((D∩U).card : ℝ) := by
  calc
    _ ≤ ∑ x ∈ U,cutIndicator D x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTU
      intro x _ _
      unfold cutIndicator
      split_ifs <;> norm_num
    _ = _ := sum_cutIndicator_eq_inter_card D U

theorem sum_cutIndicator_right_translate_le_inter_card (D T U : Finset G) (g : G)
    (hTg : ∀x∈T,x*g∈U) :
    (∑ x ∈ T,cutIndicator D (x*g))≤((D∩U).card : ℝ) := by
  have hsub : T.image (fun x => x*g)⊆U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hTg x hx
  calc
    _ = ∑ y ∈ T.image (fun x => x*g),cutIndicator D y := by
      exact (Finset.sum_image (fun x _ y _ hxy => mul_right_cancel hxy)).symm
    _ ≤ _ := sum_cutIndicator_le_inter_card D _ U hsub

/-- A changed edge is charged only at its two actual endpoints. -/
theorem cut_edge_modification_le (A B : Finset G) (g x : G) :
    abs (|cutIndicator A (x*g)-cutIndicator A x|-
        |cutIndicator B (x*g)-cutIndicator B x|)≤
      cutIndicator (A∆B) (x*g)+cutIndicator (A∆B) x := by
  by_cases hxA : x∈A <;> by_cases hyA : x*g∈A <;>
    by_cases hxB : x∈B <;> by_cases hyB : x*g∈B <;>
    norm_num [cutIndicator,Finset.mem_symmDiff,hxA,hyA,hxB,hyB]

/-- The ACTUAL local perimeter changes by at most twice the ACTUAL number
of modified vertices in a finite set containing both endpoints. -/
theorem rightLocalCutPerimeter_modification_le
    (A B T U : Finset G) (g : G) (hTU : T⊆U) (hTg : ∀x∈T,x*g∈U) :
    |rightLocalCutPerimeter A T g-rightLocalCutPerimeter B T g|≤
      2*(((A∆B)∩U).card : ℝ) := by
  unfold rightLocalCutPerimeter
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ T,
        abs (|cutIndicator A (x*g)-cutIndicator A x|-
          |cutIndicator B (x*g)-cutIndicator B x|) :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ T,(cutIndicator (A∆B) (x*g)+cutIndicator (A∆B) x) :=
      Finset.sum_le_sum (fun x _ => cut_edge_modification_le A B g x)
    _ = (∑ x ∈ T,cutIndicator (A∆B) (x*g))+
        ∑ x ∈ T,cutIndicator (A∆B) x := Finset.sum_add_distrib
    _ ≤ (((A∆B)∩U).card : ℝ)+(((A∆B)∩U).card : ℝ) :=
      add_le_add (sum_cutIndicator_right_translate_le_inter_card (A∆B) T U g hTg)
        (sum_cutIndicator_le_inter_card (A∆B) T U hTU)
    _ = _ := by ring

/-- Every finite right-displacement band is stable, with its exact lower
endpoint and actual modification count. No positive lower cutoff is required. -/
theorem rightLocalCutPerimeter_band_stability
    (A B T U : Finset G) (g : ℕ→G) (L K : ℕ)
    (hTU : T⊆U) (hshift : ∀k∈Ioc L K,∀x∈T,x*g k∈U) :
    let e : ℝ := (((A∆B)∩U).card : ℝ)
    (∀k∈Ioc L K,
      |rightLocalCutPerimeter A T (g k)-rightLocalCutPerimeter B T (g k)|≤2*e) ∧
      (∑ k ∈ Ioc L K,
        (rightLocalCutPerimeter A T (g k)-rightLocalCutPerimeter B T (g k))^2/
          (k : ℝ)^2)≤8*e^2/((L : ℝ)+1) := by
  let e : ℝ := (((A∆B)∩U).card : ℝ)
  change (∀k∈Ioc L K,
      |rightLocalCutPerimeter A T (g k)-rightLocalCutPerimeter B T (g k)|≤2*e) ∧
    (∑ k ∈ Ioc L K,
      (rightLocalCutPerimeter A T (g k)-rightLocalCutPerimeter B T (g k))^2/
        (k : ℝ)^2)≤8*e^2/((L : ℝ)+1)
  have he : 0≤e := Nat.cast_nonneg _
  have hpoint : ∀k∈Ioc L K,
      |rightLocalCutPerimeter A T (g k)-rightLocalCutPerimeter B T (g k)|≤2*e :=
    fun k hk => rightLocalCutPerimeter_modification_le A B T U (g k) hTU (hshift k hk)
  refine ⟨hpoint,?_⟩
  have hsquare : ∀k∈Ioc L K,
      (rightLocalCutPerimeter A T (g k)-rightLocalCutPerimeter B T (g k))^2≤(2*e)^2 := by
    intro k hk
    have hs := (sq_le_sq₀ (abs_nonneg
      (rightLocalCutPerimeter A T (g k)-rightLocalCutPerimeter B T (g k)))
      (mul_nonneg (by norm_num : (0 : ℝ)≤2) he)).mpr (hpoint k hk)
    simpa only [sq_abs] using hs
  have hset : Ioc L K=Ioo L (K+1) := by
    ext k
    simp only [Finset.mem_Ioc,Finset.mem_Ioo]
    omega
  calc
    _ ≤ (2*e)^2*∑ k ∈ Ioc L K,((k : ℝ)^2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      exact (div_le_div_of_nonneg_right (hsquare k hk) (sq_nonneg (k : ℝ))).trans_eq
        (by rw [div_eq_mul_inv])
    _ ≤ (2*e)^2*(2/((L : ℝ)+1)) := by
      rw [hset]
      exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le L (K+1)) (sq_nonneg _)
    _ = _ := by ring

end LocalModification

open RicciVerification.Lattice

/-- Specialization to the actual central displacement in every source rank. -/
theorem local_vertical_band_stability {m : ℕ}
    (A B T U : Finset (Point m)) (L K : ℕ)
    (hTU : T⊆U)
    (hshift : ∀k∈Ioc L K,∀x∈T,x*central m (k : ℤ)∈U) :
    let e : ℝ := (((A∆B)∩U).card : ℝ)
    (∀k∈Ioc L K,
      |rightLocalCutPerimeter A T (central m (k : ℤ))-
        rightLocalCutPerimeter B T (central m (k : ℤ))|≤2*e) ∧
      (∑ k ∈ Ioc L K,
        (rightLocalCutPerimeter A T (central m (k : ℤ))-
          rightLocalCutPerimeter B T (central m (k : ℤ)))^2/
          (k : ℝ)^2)≤8*e^2/((L : ℝ)+1) :=
  rightLocalCutPerimeter_band_stability A B T U
    (fun k => central m (k : ℤ)) L K hTU hshift

/-- Exact coordinate verification of the only enlarged-box containment used
below. This retains rank zero, radius zero and the actual central shear. -/
theorem integerBox_mul_central_mem_double {m r k : ℕ} {q : Point m}
    (hq : q∈integerBox m r) (hk : k≤r^2) :
    q*central m (k : ℤ)∈integerBox m (2*r) := by
  obtain ⟨hx,hy,hz⟩ := (mem_integerBox q).mp hq
  have hrr : (r : ℤ)≤((2*r : ℕ) : ℤ) := by
    exact_mod_cast (show r≤2*r by omega)
  have hkZ : (k : ℤ)≤(r : ℤ)^2 := by exact_mod_cast hk
  apply (mem_integerBox _).mpr
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa only [mul_x,central,Pi.zero_apply,add_zero] using (hx i).trans hrr
  · intro i
    simpa only [mul_y,central,Pi.zero_apply,add_zero] using (hy i).trans hrr
  · have hcentral : (q*central m (k : ℤ)).z=q.z+(k : ℤ) := by
      simp [central]
    rw [hcentral]
    calc
      _ ≤ |q.z|+|(k : ℤ)| := abs_add_le _ _
      _ ≤ (r : ℤ)^2+(r : ℤ)^2 :=
        add_le_add hz (by
          simpa only [abs_of_nonneg (show (0 : ℤ)≤(k : ℤ) from Nat.cast_nonneg k)] using hkZ)
      _ ≤ _ := by
        push_cast
        nlinarith only [sq_nonneg (r : ℤ)]

theorem left_integerBox_mul_central_mem_double {m r k : ℕ}
    (a : Point m) {x : Point m} (hx : x∈a • integerBox m r) (hk : k≤r^2) :
    x*central m (k : ℤ)∈a • integerBox m (2*r) := by
  apply (mem_left_integerBox a _).mpr
  simpa only [mul_assoc] using
    integerBox_mul_central_mem_double ((mem_left_integerBox a x).mp hx) hk

/-- Actual translated source boxes give an unconditional finite-band
specialization for K<=r^2. The error remains the true disagreement count
inside a*integerBox(2r); no fine-band vanishing is asserted. -/
theorem local_vertical_band_left_box_stability {m : ℕ}
    (A B : Finset (Point m)) (a : Point m) (r L K : ℕ) (hK : K≤r^2) :
    let e : ℝ := (((A∆B)∩(a • integerBox m (2*r))).card : ℝ)
    (∀k∈Ioc L K,
      |rightLocalCutPerimeter A (a • integerBox m r) (central m (k : ℤ))-
        rightLocalCutPerimeter B (a • integerBox m r) (central m (k : ℤ))|≤2*e) ∧
      (∑ k ∈ Ioc L K,
        (rightLocalCutPerimeter A (a • integerBox m r) (central m (k : ℤ))-
          rightLocalCutPerimeter B (a • integerBox m r) (central m (k : ℤ)))^2/
          (k : ℝ)^2)≤8*e^2/((L : ℝ)+1) := by
  apply local_vertical_band_stability A B
    (a • integerBox m r) (a • integerBox m (2*r)) L K
  · exact left_integerBox_monotone a (by omega)
  · intro k hk x hx
    exact left_integerBox_mul_central_mem_double a hx ((Finset.mem_Ioc.mp hk).2.trans hK)

end
end RicciVerification.L1Perimeter
end

#print axioms RicciVerification.L1Perimeter.sum_cutIndicator_eq_inter_card
#print axioms RicciVerification.L1Perimeter.sum_cutIndicator_le_inter_card
#print axioms RicciVerification.L1Perimeter.sum_cutIndicator_right_translate_le_inter_card
#print axioms RicciVerification.L1Perimeter.cut_edge_modification_le
#print axioms RicciVerification.L1Perimeter.rightLocalCutPerimeter_modification_le
#print axioms RicciVerification.L1Perimeter.rightLocalCutPerimeter_band_stability
#print axioms RicciVerification.L1Perimeter.local_vertical_band_stability
#print axioms RicciVerification.L1Perimeter.integerBox_mul_central_mem_double
#print axioms RicciVerification.L1Perimeter.left_integerBox_mul_central_mem_double
#print axioms RicciVerification.L1Perimeter.local_vertical_band_left_box_stability

