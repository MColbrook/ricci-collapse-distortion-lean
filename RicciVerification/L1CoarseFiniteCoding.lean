module

public import RicciVerification.L1CoarseApproximation
public import RicciVerification.L1CoarseQuantization
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Uniform finite codes for actual source-ball cut approximations.
The finite center family is constructed from the quotient, independent
of the cut. Its cardinal bound depends on R/k, with an explicit geometric
constant. All functions into the finite alphabet are counted; no claim
that every code is attained is made. Equal actual codes give quantitative
cut-distance estimates. These are discrete finite approximations, without
a continuum compactness or classification conclusion. Primary GPT-6
assembly reuses the owned averaging, packing and quantization proofs and
pinned Mathlib finite-image/cardinality/norm/order APIs, preserving their
original author and Apache2 attribution. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def coarseCentersInBall (a : Point 2) (R k : ℕ) : Finset (Point 2) :=
  (leftWordBall a R).image (coarseCenter k)

theorem coarseCentersInBall_actual (a : Point 2) (R k : ℕ) :
    ∀g∈coarseCentersInBall a R k,∃p : Point 2,integerDilate (k : ℤ) p=g := by
  intro g hg
  obtain ⟨p,_hp,rfl⟩ := Finset.mem_image.mp hg
  exact ⟨coarseQuotient (k : ℤ) p,rfl⟩

theorem coarseCentersInBall_local {k : ℕ} (hk : 1≤k) (a : Point 2) (R : ℕ) :
    ∀g∈coarseCentersInBall a R k,g∈leftWordBall a (R+14*k) := by
  intro g hg
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hg
  exact coarseCenter_mem_leftWordBall hk a p hp

theorem coarseCentersInBall_card {k R D : ℕ} (hk : 1≤k) (hR : R≤D*k) (a : Point 2) :
    (coarseCentersInBall a R k).card≤coarsePackingConstant (D+14) := by
  have hlen : R+14*k≤(D+14)*k := by nlinarith only [hR]
  have hb := integerDilated_centers_local_card_bound (D+14) hk a (coarseCentersInBall a R k)
    (coarseCentersInBall_actual a R k) (fun g hg =>
      (mem_leftWordBall a g).mpr (wordBall_mono hlen
        ((mem_leftWordBall a g).mp (coarseCentersInBall_local hk a R g hg))))
  exact hb

theorem coarseBallCode_card {k R D : ℕ} (hk : 1≤k) (hR : R≤D*k) (a : Point 2) (n : ℕ) :
    Fintype.card (coarseCentersInBall a R k→Fin (n+1))≤
      (n+1)^(coarsePackingConstant (D+14)) := by
  rw [cutCoarseCode_card]
  exact pow_le_pow_right₀ (by omega) (coarseCentersInBall_card hk hR a)

theorem coarseBallCode_equal_approximation (A B : Finset (Point 2)) (a : Point 2)
    {k n R : ℕ} (hk : 1≤k) (hn : 1≤n)
    (he : cutCoarseCode A (coarseCentersInBall a R k) k n hk=
      cutCoarseCode B (coarseCentersInBall a R k) k n hk)
    (x : Point 2) (hx : x∈leftWordBall a R) :
    ‖coarseApproximation (cutIndicator A) k x-coarseApproximation (cutIndicator B) k x‖≤2/(n : ℝ) := by
  exact cutCoarseCode_equal_mean_error A B (coarseCentersInBall a R k) hk hn he
    (coarseCenter k x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

theorem coarseBallCode_equal_cut_distance (A B : Finset (Point 2)) (a : Point 2)
    {k n R : ℕ} (hk : 1≤k) (hn : 1≤n)
    (he : cutCoarseCode A (coarseCentersInBall a R k) k n hk=
      cutCoarseCode B (coarseCentersInBall a R k) k n hk) :
    (∑x∈leftWordBall a R,‖cutIndicator A x-cutIndicator B x‖)≤
      (∑x∈leftWordBall a R,‖cutIndicator A x-coarseApproximation (cutIndicator A) k x‖)+
      (∑x∈leftWordBall a R,‖cutIndicator B x-coarseApproximation (cutIndicator B) k x‖)+
      (2/(n : ℝ))*(wordBallCard 2 R : ℝ) := by
  have hp (x : Point 2) (hx : x∈leftWordBall a R) :
      ‖cutIndicator A x-cutIndicator B x‖≤
        ‖cutIndicator A x-coarseApproximation (cutIndicator A) k x‖+
        ‖cutIndicator B x-coarseApproximation (cutIndicator B) k x‖+2/(n : ℝ) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (cutIndicator A x)
      (coarseApproximation (cutIndicator A) k x) (cutIndicator B x)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (coarseApproximation (cutIndicator A) k x)
      (coarseApproximation (cutIndicator B) k x) (cutIndicator B x)
    have hr : ‖coarseApproximation (cutIndicator B) k x-cutIndicator B x‖=
        ‖cutIndicator B x-coarseApproximation (cutIndicator B) k x‖ := norm_sub_rev _ _
    rw [hr] at h2
    have hcode := coarseBallCode_equal_approximation A B a hk hn he x hx
    linarith only [h1,h2,hcode]
  calc
    _ ≤ ∑x∈leftWordBall a R,(‖cutIndicator A x-coarseApproximation (cutIndicator A) k x‖+
        ‖cutIndicator B x-coarseApproximation (cutIndicator B) k x‖+2/(n : ℝ)) := Finset.sum_le_sum hp
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,leftWordBall_card]
      ring

theorem source_regular_equal_coarse_code_distance {A A' : Finset (Point 2)} {B N k r n : ℕ}
    (hA : SourceRegularThrough A B N) (hB : SourceRegularThrough A' B N)
    (hk : 1≤k) (hn : 1≤n) (hr : 1≤r) (hkr : k≤r) (hN : 57*r≤N) (a : Point 2)
    (he : cutCoarseCode A (coarseCentersInBall a r k) k n hk=
      cutCoarseCode A' (coarseCentersInBall a r k) k n hk) :
    (∑x∈leftWordBall a r,‖cutIndicator A x-cutIndicator A' x‖)/(r : ℝ)^6≤
      2*(3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*57^5*((k : ℝ)/(r : ℝ))+
        2*3^5/(n : ℝ) := by
  have hrR : (0 : ℝ)<r := by exact_mod_cast (show 0<r by omega)
  have hrpow : (0 : ℝ)<(r : ℝ)^6 := pow_pos hrR 6
  have hEA := source_regular_coarseApproximation_normalized hA hk hr hkr hN a
  have hEB := source_regular_coarseApproximation_normalized hB hk hr hkr hN a
  have hcardNat := wordBallCard_upper_power 2 r hr
  have hcard : (wordBallCard 2 r : ℝ)≤3^5*(r : ℝ)^6 := by exact_mod_cast hcardNat
  have hvol : (wordBallCard 2 r : ℝ)/(r : ℝ)^6≤3^5 := (div_le_iff₀ hrpow).mpr hcard
  have hdist := coarseBallCode_equal_cut_distance A A' a hk hn he
  have hquant : (2/(n : ℝ))*((wordBallCard 2 r : ℝ)/(r : ℝ)^6)≤(2/(n : ℝ))*3^5 :=
    mul_le_mul_of_nonneg_left hvol (by positivity)
  calc
    _ ≤ ((∑x∈leftWordBall a r,‖cutIndicator A x-coarseApproximation (cutIndicator A) k x‖)+
        (∑x∈leftWordBall a r,‖cutIndicator A' x-coarseApproximation (cutIndicator A') k x‖)+
        (2/(n : ℝ))*(wordBallCard 2 r : ℝ))/(r : ℝ)^6 :=
      div_le_div_of_nonneg_right hdist hrpow.le
    _ = (∑x∈leftWordBall a r,‖cutIndicator A x-coarseApproximation (cutIndicator A) k x‖)/(r : ℝ)^6+
        (∑x∈leftWordBall a r,‖cutIndicator A' x-coarseApproximation (cutIndicator A') k x‖)/(r : ℝ)^6+
        (2/(n : ℝ))*((wordBallCard 2 r : ℝ)/(r : ℝ)^6) := by ring
    _ ≤ ((3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*57^5*((k : ℝ)/(r : ℝ)))+
        ((3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*57^5*((k : ℝ)/(r : ℝ)))+
        (2/(n : ℝ))*3^5 := add_le_add (add_le_add hEA hEB) hquant
    _ = _ := by ring

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.coarseCentersInBall
#print axioms RicciVerification.L1Perimeter.coarseCentersInBall_actual
#print axioms RicciVerification.L1Perimeter.coarseCentersInBall_local
#print axioms RicciVerification.L1Perimeter.coarseCentersInBall_card
#print axioms RicciVerification.L1Perimeter.coarseBallCode_card
#print axioms RicciVerification.L1Perimeter.coarseBallCode_equal_approximation
#print axioms RicciVerification.L1Perimeter.coarseBallCode_equal_cut_distance
#print axioms RicciVerification.L1Perimeter.source_regular_equal_coarse_code_distance
