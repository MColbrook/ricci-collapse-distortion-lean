module

public import RicciVerification.L1RegularBoundaryPacking
import Mathlib.Tactic.Ring

/-! Fixed-scale boundary tubes for actual regular H5 cuts. A genuine finite
maximal separated net and disjoint starting-point energy packing give the
codimension-one tube estimate. All constants below are exact natural
numbers checked by kernel arithmetic. This is not a multiscale corona
or Carleson estimate. The actual maximal-net supplier and canonical
finite-union cardinality inequality are reused with attribution. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

 def boundaryStarts (A : Finset (Point 2)) : Finset (Point 2) :=
    A.filter (fun b => ∃s : Letter 2,b*s.value∉A)

 def boundaryWordTube (A : Finset (Point 2)) (a : Point 2) (R r : ℕ) : Finset (Point 2) :=
    (leftWordBall a R).filter (fun x => ∃b∈boundaryStarts A,x∈leftWordBall b r)

 theorem exists_boundary_tube_net (A : Finset (Point 2)) (a : Point 2) (R r : ℕ) :
    ∃S : Finset (Point 2),S⊆boundaryStarts A∩leftWordBall a (R+r) ∧ WordSeparated r S ∧
      ∀x∈boundaryWordTube A a R r,∃b∈S,x∈leftWordBall b (3*r) := by
  classical
  obtain ⟨S,hsub,hsep,hcover⟩ := exists_word_separated_net
    (boundaryStarts A∩leftWordBall a (R+r)) r
  refine ⟨S,hsub,hsep,?_⟩
  intro x hx
  obtain ⟨hxB,b,hb,hxb⟩ := Finset.mem_filter.mp hx
  have hbB : b∈leftWordBall a (R+r) := by
    apply (mem_leftWordBall a b).mpr
    have h := mul_mem_wordBall ((mem_leftWordBall a x).mp hxB)
      (inv_mem_wordBall ((mem_leftWordBall b x).mp hxb))
    simpa [mul_inv_rev,mul_assoc] using h
  obtain ⟨c,hc,hcb⟩ := hcover b (Finset.mem_inter.mpr ⟨hb,hbB⟩)
  refine ⟨c,hc,(mem_leftWordBall c x).mpr ?_⟩
  have h := mul_mem_wordBall hcb ((mem_leftWordBall b x).mp hxb)
  simpa [mul_assoc,show 2*r+r=3*r by omega] using h

 theorem sourceRegularThrough_boundary_tube {A : Finset (Point 2)} {B N R r : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (hr : 1≤r) (hN : R+2*r≤N) :
    (boundaryWordTube A a R r).card≤177147*B^10*(R+2*r)^5*r := by
  classical
  obtain ⟨S,hsub,hsep,hcover⟩ := exists_boundary_tube_net A a R r
  have hcenters : ∀b∈S,b∈leftWordBall a (R+r) :=
    fun b hb => (Finset.mem_inter.mp (hsub hb)).2
  have hcross : ∀b∈S,b∈A ∧ ∃s : Letter 2,b*s.value∉A := by
    intro b hb
    exact Finset.mem_filter.mp (Finset.mem_inter.mp (hsub hb)).1
  have hpack := sourceRegularThrough_boundary_packing hreg a hr
    (show (R+r)+r≤N by omega) hcenters hsep hcross
  have hcard : (boundaryWordTube A a R r).card≤S.card*wordBallCard 2 (3*r) := by
    calc
      _ ≤ (S.biUnion (fun b => leftWordBall b (3*r))).card :=
        Finset.card_le_card (fun x hx => Finset.mem_biUnion.mpr (hcover x hx))
      _ ≤ ∑ b ∈ S,(leftWordBall b (3*r)).card := Finset.card_biUnion_le
      _ = _ := by simp
  have hu : wordBallCard 2 (3*r)≤177147*r^6 := by
    calc
      _ ≤ 3^(2*2+1)*(3*r)^(2*2+2) := wordBallCard_upper_power 2 (3*r) (by omega)
      _ = _ := by ring
  calc
    _ ≤ S.card*wordBallCard 2 (3*r) := hcard
    _ ≤ S.card*(177147*r^6) := Nat.mul_le_mul_left S.card hu
    _ = 177147*r*(S.card*r^5) := by ring
    _ ≤ 177147*r*(B^10*((R+r)+r)^5) := Nat.mul_le_mul_left (177147*r) hpack
    _ = _ := by ring

 theorem sourceRegularThrough_boundary_tube_uniform {A : Finset (Point 2)} {B N R r : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2) (hr : 1≤r) (hrR : r≤R)
    (hN : 3*R≤N) : (boundaryWordTube A a R r).card≤43046721*B^10*R^5*r := by
  have h := sourceRegularThrough_boundary_tube hreg a hr (show R+2*r≤N by omega)
  have hp : (R+2*r)^5≤(3*R)^5 := Nat.pow_le_pow_left (by omega) 5
  calc
    _ ≤ 177147*B^10*(R+2*r)^5*r := h
    _ ≤ 177147*B^10*(3*R)^5*r :=
      Nat.mul_le_mul_right r (Nat.mul_le_mul_left (177147*B^10) hp)
    _ = _ := by ring

end
end RicciVerification.L1Perimeter

#print axioms RicciVerification.L1Perimeter.boundaryStarts
#print axioms RicciVerification.L1Perimeter.boundaryWordTube
#print axioms RicciVerification.L1Perimeter.exists_boundary_tube_net
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_boundary_tube
#print axioms RicciVerification.L1Perimeter.sourceRegularThrough_boundary_tube_uniform