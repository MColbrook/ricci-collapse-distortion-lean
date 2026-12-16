module

public import RicciVerification.L1WhitneyErrorTail
public import RicciVerification.L1NearbyBoundary
public import RicciVerification.L1BoundaryTube
public import RicciVerification.L1BoundaryNetMass
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual scale-band boundary covering for every discrete vertical edge.
Author: primary Codex AI. Reuses actual integer central words, first signed
predicate crossings, constructed boundary nets/labels and cell geometry with
their separately recorded authorship. Canonical natural minimum selection,
finite sets, group products, powers and kernel arithmetic retain pinned
Lean/Mathlib Apache 2.0 notices. No cover or boundary accessibility is assumed.
Each positive shift up to the top squared radius belongs to one constructed
16-adic band. An actual cut phase change has an original inside signed-letter
crossing within10r, including starts outside the cut. Its actual boundary label
places the edge start within15r of a net center. The finite boundary set uses
the enlarged ACTUAL parent ball, retaining its trim allowance. This is a cover
of real vertical edges, not a cut-profile or corona estimate. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1ScaleBandBoundaryCover
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CommonRegionCellGeometry L1BoundaryNetMass L1MacroscopicChargePacking
attribute [local instance] Classical.propDecidable

def lowerRadius (j : ℕ) : ℕ := if j=0 then 0 else innerRadius (j-1)
def InBand (j k : ℕ) : Prop := (lowerRadius j)^2<k ∧ k≤(innerRadius j)^2

theorem lowerRadius_zero : lowerRadius 0=0 := by simp [lowerRadius]
theorem lowerRadius_succ (j : ℕ) : lowerRadius (j+1)=innerRadius j := by simp [lowerRadius]

theorem band_unique {j l k : ℕ} (hj : InBand j k) (hl : InBand l k) : j=l := by
  have hnot (a b : ℕ) (hab : a<b) (ha : InBand a k) (hb : InBand b k) : False := by
    have hb0 : b≠0 := by omega
    have hle : innerRadius a≤lowerRadius b := by
      rw [lowerRadius,if_neg hb0]
      exact innerRadius_monotone (by omega)
    have hpow := Nat.pow_le_pow_left hle 2
    exact (not_lt_of_ge (ha.2.trans hpow)) hb.1
  rcases lt_trichotomy j l with h | h | h
  · exact False.elim (hnot j l h hj hl)
  · exact h
  · exact False.elim (hnot l j h hl hj)

theorem exists_band {k T : ℕ} (hk : 1≤k) (hK : k≤(innerRadius T)^2) :
    ∃j : ℕ,j≤T ∧ InBand j k := by
  have he : ∃j : ℕ,k≤(innerRadius j)^2 := ⟨T,hK⟩
  let j := Nat.find he
  have hj : k≤(innerRadius j)^2 := Nat.find_spec he
  have hjT : j≤T := Nat.find_min' he hK
  refine ⟨j,hjT,?_,hj⟩
  by_cases hj0 : j=0
  · rw [hj0,lowerRadius_zero]
    simpa using (show 0<k by omega)
  · rw [lowerRadius,if_neg hj0]
    exact lt_of_not_ge (Nat.find_min he (show j-1<j by omega))

/-- BOTH endpoint budgets are retained when an exterior start is reversed. -/
theorem vertical_change_inside_crossing (A : Finset (Point 2)) (x : Point 2)
    {r k : ℕ} (hr : 1≤r) (hk : k≤r^2)
    (hdiff : ¬(x∈A ↔ x*central 2 (k : ℤ)∈A)) :
    ∃b∈boundaryStarts A,b∈leftWordBall x (10*r) := by
  have hc : central 2 (k : ℤ)∈wordBall 2 (10*r) :=
    wordBall_mono (by omega) (central_nat_mem_wordBall (0 : Fin 2) k r hk)
  have hpath : x⁻¹*(x*central 2 (k : ℤ))∈wordBall 2 (10*r) := by
    simpa only [inv_mul_cancel_left] using hc
  by_cases hx : x∈A
  · have hy : x*central 2 (k : ℤ)∉A := fun h => hdiff (iff_of_true hx h)
    obtain ⟨b,step,hb,hout,hbpath,_hend⟩ :=
      exists_word_ball_predicate_crossing (fun p => p∈A) x _ hx hy hpath
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,⟨step,hout⟩⟩,(mem_leftWordBall x b).mpr hbpath⟩
  · have hy : x*central 2 (k : ℤ)∈A := by
      by_contra h
      exact hdiff (iff_of_false hx h)
    obtain ⟨b,step,hb,hout,_hbpath,hend⟩ :=
      exists_word_ball_predicate_crossing (fun p => p∉A) x _ hx (by simpa using hy) hpath
    have hIn : b*step.value∈A := not_not.mp hout
    have hOut : (b*step.value)*step.reverse.value∉A := by
      simpa only [Letter.value_reverse,mul_inv_cancel_right] using hb
    exact ⟨b*step.value,Finset.mem_filter.mpr ⟨hIn,⟨step.reverse,hOut⟩⟩,
      (mem_leftWordBall x _).mpr hend⟩

theorem actual_band_node_cover (A : Finset (Point 2)) (parent x : Point 2)
    (R T j k : ℕ) (hx : x∈leftWordBall parent R) (hj : j≤T) (hk : InBand j k)
    (hdiff : ¬(x∈A ↔ x*central 2 (k : ℤ)∈A)) :
    ∃a∈innerNet (actualBoundaryStarts A parent (R+10*innerRadius T)) j,
      x∈leftWordBall a (15*innerRadius j) := by
  let B := actualBoundaryStarts A parent (R+10*innerRadius T)
  obtain ⟨b,hb,hbx⟩ := vertical_change_inside_crossing A x
    (Nat.succ_le_iff.mpr (innerRadius_pos j)) hk.2 hdiff
  have hbB : b∈B := by
    obtain ⟨hbA,hbc⟩ := Finset.mem_filter.mp hb
    apply (mem_actualBoundaryStarts_iff A parent b _).mpr
    refine ⟨hbA,?_,hbc⟩
    apply (mem_leftWordBall parent b).mpr
    have h := mul_mem_wordBall ((mem_leftWordBall parent x).mp hx)
      ((mem_leftWordBall x b).mp hbx)
    have hrad : R+10*innerRadius j≤R+10*innerRadius T :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 10 (innerRadius_monotone hj)) R
    exact wordBall_mono hrad (by simpa only [mul_assoc,mul_inv_cancel_left] using h)
  let a : InnerVertex B j := innerLabel B j ⟨b,hbB⟩
  have hab := innerLabel_wordBall B j ⟨b,hbB⟩
  have hxb : b⁻¹*x∈wordBall 2 (10*innerRadius j) := by
    have h := inv_mem_wordBall ((mem_leftWordBall x b).mp hbx)
    simpa only [mul_inv_rev,inv_inv] using h
  refine ⟨a.val,a.property,(mem_leftWordBall a.val x).mpr ?_⟩
  have h := mul_mem_wordBall hab hxb
  simpa only [mul_assoc,mul_inv_cancel_left,
    show 5*innerRadius j+10*innerRadius j=15*innerRadius j by omega] using h

end
end RicciVerification.L1ScaleBandBoundaryCover

#print axioms RicciVerification.L1ScaleBandBoundaryCover.lowerRadius
#print axioms RicciVerification.L1ScaleBandBoundaryCover.InBand
#print axioms RicciVerification.L1ScaleBandBoundaryCover.lowerRadius_zero
#print axioms RicciVerification.L1ScaleBandBoundaryCover.lowerRadius_succ
#print axioms RicciVerification.L1ScaleBandBoundaryCover.band_unique
#print axioms RicciVerification.L1ScaleBandBoundaryCover.exists_band
#print axioms RicciVerification.L1ScaleBandBoundaryCover.vertical_change_inside_crossing
#print axioms RicciVerification.L1ScaleBandBoundaryCover.actual_band_node_cover
