module

public import RicciVerification.L1CoarseAverage
public import RicciVerification.L1CoarseOverlap
public import RicciVerification.L1WordEnergyCover
public import RicciVerification.L1CutRegularScales
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-! Actual piecewise constant approximation by the source LEFT coarse cells.
The center of each point is constructed from the proved Euclidean quotient,
and its cell membership/constancy follow from the actual unique group
factorization. Error bounds use proved cell averaging and finite packing,
with exact larger edge-start radius R+56k. Primary GPT-6 assembly reuses
these owned proofs and pinned Mathlib finite sums/order/scalar APIs,
retaining their original authors and Apache2 attribution. No compactness,
all-direction monotone classification, corona or NY endpoint is assumed. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def coarseCenter (k : ℕ) (p : Point 2) : Point 2 :=
  integerDilate (k : ℤ) (coarseQuotient (k : ℤ) p)

theorem point_mem_own_coarseCell {k : ℕ} (hk : 1≤k) (p : Point 2) :
    p∈coarseCell (coarseCenter k p) k := by
  classical
  have hkZ : (0 : ℤ)<k := by omega
  apply Finset.mem_map.mpr
  refine ⟨coarseRemainder (k : ℤ) p,?_,?_⟩
  · exact (mem_coarseRepresentatives _).mpr (coarseRemainder_isCoarse hkZ p)
  · exact coarse_left_factorization (k : ℤ) p

theorem coarseCenter_eq_of_cell_mem {k : ℕ} (hk : 1≤k) (a p : Point 2)
    (ha : ∃q : Point 2,integerDilate (k : ℤ) q=a) (hp : p∈coarseCell a k) :
    coarseCenter k p=a := by
  classical
  obtain ⟨q,rfl⟩ := ha
  obtain ⟨c,hc,he⟩ := Finset.mem_map.mp hp
  change integerDilate (k : ℤ) q*c=p at he
  have hkZ : (0 : ℤ)<k := by omega
  have hq := (coarse_left_unique hkZ p q c ((mem_coarseRepresentatives c).mp hc) he).1
  unfold coarseCenter
  rw [hq]

theorem coarseCenter_mem_leftWordBall {k R : ℕ} (hk : 1≤k) (a p : Point 2)
    (hp : p∈leftWordBall a R) : coarseCenter k p∈leftWordBall a (R+14*k) := by
  have hpc := coarseCell_subset_leftWordBall hk (coarseCenter k p)
    (point_mem_own_coarseCell hk p)
  have hcp := (leftWordBall_mem_comm p (coarseCenter k p)).mp hpc
  exact leftWordBall_subset_of_center_mem hp hcp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coarseApproximation (F : Point 2→E) (k : ℕ) (p : Point 2) : E :=
  coarseCellMean F (coarseCenter k p) k

theorem coarse_centers_family_mean_error (F : Point 2→E) {k R : ℕ} (hk : 1≤k)
    (a : Point 2) (S : Finset (Point 2))
    (hS : ∀g∈S,∃p : Point 2,integerDilate (k : ℤ) p=g)
    (hball : ∀g∈S,g∈leftWordBall a R) :
    (∑g∈S,∑x∈coarseCell g k,‖F x-coarseCellMean F g k‖)≤
      (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(k : ℝ)*
        leftHorizontalEnergy F a (R+42*k) := by
  have hcoef : 0≤(3^5*28^7 : ℝ)*(k : ℝ) := by positivity
  calc
    _ ≤ ∑g∈S,(3^5*28^7 : ℝ)*(k : ℝ)*leftHorizontalEnergy F g (42*k) :=
      Finset.sum_le_sum fun g _ => source_coarse_cell_mean_poincare F g hk
    _ = (3^5*28^7 : ℝ)*(k : ℝ)*(∑g∈S,leftHorizontalEnergy F g (42*k)) := by
      rw [Finset.mul_sum]
    _ ≤ (3^5*28^7 : ℝ)*(k : ℝ)*
        ((coarsePackingConstant 42 : ℝ)*leftHorizontalEnergy F a (R+42*k)) :=
      mul_le_mul_of_nonneg_left (integerDilated_local_energy_sum F 42 hk a S hS hball) hcoef
    _ = _ := by ring

theorem source_coarseApproximation_sum_error (F : Point 2→E) {k : ℕ} (hk : 1≤k)
    (a : Point 2) (R : ℕ) :
    (∑x∈leftWordBall a R,‖F x-coarseApproximation F k x‖)≤
      (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(k : ℝ)*
        leftHorizontalEnergy F a (R+56*k) := by
  classical
  let S := (leftWordBall a R).image (coarseCenter k)
  have hS : ∀g∈S,∃p : Point 2,integerDilate (k : ℤ) p=g := by
    intro g hg
    obtain ⟨p,_hp,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨coarseQuotient (k : ℤ) p,rfl⟩
  have hball : ∀g∈S,g∈leftWordBall a (R+14*k) := by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hg
    exact coarseCenter_mem_leftWordBall hk a p hp
  have hcover : ∀x∈leftWordBall a R,∃g∈S,x∈coarseCell g k := by
    intro x hx
    exact ⟨coarseCenter k x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,point_mem_own_coarseCell hk x⟩
  calc
    _ ≤ ∑g∈S,∑x∈coarseCell g k,‖F x-coarseApproximation F k x‖ :=
      finite_cover_nonnegative_sum (leftWordBall a R) S (fun g => coarseCell g k)
        (fun x => ‖F x-coarseApproximation F k x‖) (fun x => norm_nonneg _) hcover
    _ = ∑g∈S,∑x∈coarseCell g k,‖F x-coarseCellMean F g k‖ := by
      apply Finset.sum_congr rfl
      intro g hg
      apply Finset.sum_congr rfl
      intro x hx
      rw [coarseApproximation,coarseCenter_eq_of_cell_mem hk g x (hS g hg) hx]
    _ ≤ (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(k : ℝ)*
        leftHorizontalEnergy F a (R+14*k+42*k) :=
      coarse_centers_family_mean_error F hk a S hS hball
    _ = _ := by rw [show R+14*k+42*k=R+56*k by omega]

theorem source_regular_coarseApproximation_error {A : Finset (Point 2)} {B N k R : ℕ}
    (hreg : SourceRegularThrough A B N) (hk : 1≤k) (hR : 1≤R)
    (hN : R+56*k≤N) (a : Point 2) :
    (∑x∈leftWordBall a R,‖cutIndicator A x-coarseApproximation (cutIndicator A) k x‖)≤
      (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(k : ℝ)*
        ((B : ℝ)^5*((R+56*k : ℕ) : ℝ)^5) := by
  have hcoef : 0≤(3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(k : ℝ) := by positivity
  exact (source_coarseApproximation_sum_error (cutIndicator A) hk a R).trans
    (mul_le_mul_of_nonneg_left (hreg.2.2.1 a (R+56*k) (by omega) hN) hcoef)

theorem source_regular_coarseApproximation_normalized {A : Finset (Point 2)} {B N k r : ℕ}
    (hreg : SourceRegularThrough A B N) (hk : 1≤k) (hr : 1≤r)
    (hkr : k≤r) (hN : 57*r≤N) (a : Point 2) :
    (∑x∈leftWordBall a r,‖cutIndicator A x-coarseApproximation (cutIndicator A) k x‖)/(r : ℝ)^6≤
      (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*57^5*((k : ℝ)/(r : ℝ)) := by
  have hrR : (0 : ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hu := source_regular_coarseApproximation_error hreg hk hr (show r+56*k≤N by omega) a
  have hrad : ((r+56*k : ℕ) : ℝ)≤57*(r : ℝ) := by
    exact_mod_cast (show r+56*k≤57*r by omega)
  have hp : (((r+56*k : ℕ) : ℝ))^5≤(57*(r : ℝ))^5 := by gcongr
  have hcoef : 0≤(3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(k : ℝ) := by positivity
  apply (div_le_iff₀ (pow_pos hrR 6)).mpr
  calc
    _ ≤ (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(k : ℝ)*
        ((B : ℝ)^5*((r+56*k : ℕ) : ℝ)^5) := hu
    _ ≤ (3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(k : ℝ)*
        ((B : ℝ)^5*(57*(r : ℝ))^5) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) hcoef
    _ = _ := by field_simp [hrR.ne'] <;> ring

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.coarseCenter
#print axioms RicciVerification.L1Perimeter.point_mem_own_coarseCell
#print axioms RicciVerification.L1Perimeter.coarseCenter_eq_of_cell_mem
#print axioms RicciVerification.L1Perimeter.coarseCenter_mem_leftWordBall
#print axioms RicciVerification.L1Perimeter.coarseApproximation
#print axioms RicciVerification.L1Perimeter.coarse_centers_family_mean_error
#print axioms RicciVerification.L1Perimeter.source_coarseApproximation_sum_error
#print axioms RicciVerification.L1Perimeter.source_regular_coarseApproximation_error
#print axioms RicciVerification.L1Perimeter.source_regular_coarseApproximation_normalized
