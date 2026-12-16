module

public import RicciVerification.L1CoarseFiniteCoding
public import RicciVerification.L1IntegerBoxes
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Scale-independent integer labels for origin-centered coarse codes.
The actual quotient is bounded by actual signed-word coordinates after
integer dilation. Fixed D bounds the label set independently of radius,
scale and cut, when R<=D*k and k>=1. Localization here is explicitly at
the identity; no unproved translation convention or cross-scale metric
comparison is introduced. Primary GPT-6 assembly reuses the owned exact
word-coordinate/box, coarse-cell and finite-code proofs and pinned Mathlib
ordered-ring/cardinality APIs with original Apache2 attribution. No
continuum compactness, convergence or classification is concluded. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice
open Finset
open scoped BigOperators

theorem integerDilate_wordBall_preimage_box {m k R D : ℕ} (hk : 1≤k) (hR : R≤D*k)
    (p : Point m) (hp : integerDilate (k : ℤ) p∈wordBall m R) : p∈integerBox m D := by
  have hkZ : (0 : ℤ)<k := by omega
  have hRZ : (R : ℤ)≤(D : ℤ)*(k : ℤ) := by exact_mod_cast hR
  have hb := wordBall_coordinate_bounds hp
  apply (mem_integerBox p).mpr
  refine ⟨?_,?_,?_⟩
  · intro j
    have hh := (hb.1 j).trans hRZ
    change |(k : ℤ)*p.x j|≤(D : ℤ)*(k : ℤ) at hh
    rw [abs_mul,abs_of_pos hkZ,mul_comm (D : ℤ) (k : ℤ)] at hh
    exact (mul_le_mul_iff_right₀ hkZ).mp hh
  · intro j
    have hh := (hb.2.1 j).trans hRZ
    change |(k : ℤ)*p.y j|≤(D : ℤ)*(k : ℤ) at hh
    rw [abs_mul,abs_of_pos hkZ,mul_comm (D : ℤ) (k : ℤ)] at hh
    exact (mul_le_mul_iff_right₀ hkZ).mp hh
  · have hs : (R : ℤ)^2≤((D : ℤ)*(k : ℤ))^2 := by gcongr
    have hh := hb.2.2.trans hs
    change |(k : ℤ)*(k : ℤ)*p.z|≤((D : ℤ)*(k : ℤ))^2 at hh
    rw [abs_mul,abs_of_pos (mul_pos hkZ hkZ)] at hh
    have he : ((D : ℤ)*(k : ℤ))^2=((k : ℤ)*(k : ℤ))*(D : ℤ)^2 := by ring
    rw [he] at hh
    exact (mul_le_mul_iff_right₀ (mul_pos hkZ hkZ)).mp hh

theorem coarseQuotient_wordBall_mem_box {k R D : ℕ} (hk : 1≤k) (hR : R≤D*k)
    (p : Point 2) (hp : p∈wordBall 2 R) :
    coarseQuotient (k : ℤ) p∈integerBox 2 (D+14) := by
  have hp1 : p∈leftWordBall (1 : Point 2) R := (mem_leftWordBall _ _).mpr (by simpa using hp)
  have hc := (mem_leftWordBall (1 : Point 2) (coarseCenter k p)).mp
    (coarseCenter_mem_leftWordBall hk 1 p hp1)
  simp only [inv_one,one_mul] at hc
  have hlen : R+14*k≤(D+14)*k := by nlinarith only [hR]
  exact integerDilate_wordBall_preimage_box hk hlen (coarseQuotient (k : ℤ) p) hc

def cutCoarseLabelCode (A : Finset (Point 2)) (D k n : ℕ) (hk : 1≤k) :
    integerBox 2 (D+14)→Fin (n+1) := fun q =>
  unitMeanCode n (coarseCellMean (cutIndicator A) (integerDilate (k : ℤ) q) k)
    (cutCoarseMean_unit A (integerDilate (k : ℤ) q) hk)

theorem cutCoarseLabelCode_card (D n : ℕ) :
    Fintype.card (integerBox 2 (D+14)→Fin (n+1))=(n+1)^((integerBox 2 (D+14)).card) := by simp

theorem cutCoarseLabelCode_equal_coarseCode {A B : Finset (Point 2)} {k R D n : ℕ}
    (hk : 1≤k) (hR : R≤D*k) (he : cutCoarseLabelCode A D k n hk=cutCoarseLabelCode B D k n hk) :
    cutCoarseCode A (coarseCentersInBall (1 : Point 2) R k) k n hk=
      cutCoarseCode B (coarseCentersInBall (1 : Point 2) R k) k n hk := by
  funext g
  obtain ⟨p,hp,hpg⟩ := Finset.mem_image.mp g.property
  have hpB : p∈wordBall 2 R := by
    simpa only [inv_one,one_mul] using (mem_leftWordBall (1 : Point 2) p).mp hp
  have hq := coarseQuotient_wordBall_mem_box hk hR p hpB
  have hh := congrFun he ⟨coarseQuotient (k : ℤ) p,hq⟩
  have hcenter : integerDilate (k : ℤ) (coarseQuotient (k : ℤ) p)=(g : Point 2) := hpg
  simpa only [cutCoarseLabelCode,cutCoarseCode,hcenter] using hh

theorem source_regular_equal_label_code_distance {A A' : Finset (Point 2)} {B N k r D n : ℕ}
    (hA : SourceRegularThrough A B N) (hB : SourceRegularThrough A' B N)
    (hk : 1≤k) (hn : 1≤n) (hr : 1≤r) (hkr : k≤r) (hD : r≤D*k) (hN : 57*r≤N)
    (he : cutCoarseLabelCode A D k n hk=cutCoarseLabelCode A' D k n hk) :
    (∑x∈leftWordBall (1 : Point 2) r,‖cutIndicator A x-cutIndicator A' x‖)/(r : ℝ)^6≤
      2*(3^5*28^7 : ℝ)*(coarsePackingConstant 42 : ℝ)*(B : ℝ)^5*57^5*((k : ℝ)/(r : ℝ))+
        2*3^5/(n : ℝ) := by
  exact source_regular_equal_coarse_code_distance hA hB hk hn hr hkr hN 1
    (cutCoarseLabelCode_equal_coarseCode hk hD he)

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.integerDilate_wordBall_preimage_box
#print axioms RicciVerification.L1Perimeter.coarseQuotient_wordBall_mem_box
#print axioms RicciVerification.L1Perimeter.cutCoarseLabelCode
#print axioms RicciVerification.L1Perimeter.cutCoarseLabelCode_card
#print axioms RicciVerification.L1Perimeter.cutCoarseLabelCode_equal_coarseCode
#print axioms RicciVerification.L1Perimeter.source_regular_equal_label_code_distance
