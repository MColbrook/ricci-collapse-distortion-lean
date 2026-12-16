module

public import RicciVerification.L1IntrinsicGraphSlices
public import RicciVerification.L1GraphHilbertLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A genuine uniform localized H5 graph estimate with actual integer
boundary counts. H3 localization is the already constructed word-ball
cutoff; no Poincare or slice-energy estimate is assumed. The explicit
geometric word-slope hypothesis yields all slice edge bounds. This is a
discrete intrinsic-graph ingredient only, not the NY theorem for arbitrary
finite cuts; the required all-cut corona/packing reduction remains open. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Finset
open scoped BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice RicciVerification.HilbertVertical

/-- True localized intrinsic-epigraph bound for arbitrary integer heights.
Only actual slice horizontal Lipschitz bounds are inputs; all compact
support, cutoff amplitude and global Hilbert bounds are discharged. -/
theorem local_graph_vertical_slice_bound (f : Point 1 → ℤ → ℤ)
    (I : Finset ℤ) {R : ℕ} (hR : 1 ≤ R) {L : ℝ} (hL : 0 ≤ L)
    (hedge : ∀ y ∈ I, ∀ (h : Point 1) (s : Letter 1),
      h ∈ wordBall 1 (21*R+1) → h*s.value ∈ wordBall 1 (21*R+1) →
        |(f (h*s.value) y : ℝ)-f h y| ≤ L) :
    (∑ k ∈ Finset.Ioc 0 (R^2),
      (graphVerticalPerimeter f ((ballFinset 1 R).product I) (k : ℤ))^2 / (k : ℝ)^2) ≤
      147456 * (wordBallCard 1 R : ℝ) * (wordBallCard 1 (21*R) : ℝ) * (I.card : ℝ)^2 * L^2 := by
  classical
  let S := ballFinset 1 R
  let U (y : ℤ) := localized R (fun h => (f h y : ℝ))
  let N : ℝ := ((S.card*I.card : ℕ) : ℝ)
  have hN : 0 ≤ N := by dsimp [N];positivity
  have hpoint (k : ℕ) (hk : k ≤ R^2) :
      (graphVerticalPerimeter f (S.product I) (k : ℤ))^2 ≤
        N * ∑ y ∈ I, differenceEnergy (Z 1 (k : ℤ)) (U y) := by
    have hP : graphVerticalPerimeter f (S.product I) (k : ℤ) =
        ∑ y ∈ I, ∑ h ∈ S, |(f (h*central 1 (k : ℤ)) y : ℝ)-f h y| := by
      rw [graphVerticalPerimeter_eq,Finset.product_eq_sprod,Finset.sum_product,Finset.sum_comm]
    rw [hP]
    have hC := Finset.sum_mul_sq_le_sq_mul_sq (I.product S)
      (fun _ => (1 : ℝ)) (fun b => |(f (b.2*central 1 (k : ℤ)) b.1 : ℝ)-f b.2 b.1|)
    simp only [Finset.product_eq_sprod,one_mul,one_pow,Finset.sum_const,Finset.card_product,nsmul_eq_mul,
      mul_one,Finset.sum_product] at hC
    have henergy (y : ℤ) :
        (∑ h ∈ S, |(f (h*central 1 (k : ℤ)) y : ℝ)-f h y|^2) ≤
          differenceEnergy (Z 1 (k : ℤ)) (U y) := by
      have hb := sum_norm_sq_le_energy S (latticeShift (Z 1 (k : ℤ)) (U y)-U y)
      have he : (∑ h ∈ S, |(f (h*central 1 (k : ℤ)) y : ℝ)-f h y|^2) =
          ∑ h ∈ S, ‖(latticeShift (Z 1 (k : ℤ)) (U y)-U y) h‖^2 := by
        apply Finset.sum_congr rfl
        intro h hh
        have hm := localized_center_difference (0 : Fin 1) hR
          (fun h => (f h y : ℝ)) (mem_ballFinset.mp hh) hk
        change |(f (h*central 1 (k : ℤ)) y : ℝ)-f h y|^2 =
          ‖U y (h*Z 1 (k : ℤ))-U y h‖^2
        rw [hm,Real.norm_eq_abs]
        rfl
      exact he.trans_le hb
    calc
      _ ≤ ((I.card*S.card : ℕ) : ℝ) *
          ∑ y ∈ I, ∑ h ∈ S, |(f (h*central 1 (k : ℤ)) y : ℝ)-f h y|^2 := hC
      _ = N * ∑ y ∈ I, ∑ h ∈ S, |(f (h*central 1 (k : ℤ)) y : ℝ)-f h y|^2 := by
        dsimp [N];rw [Nat.mul_comm I.card S.card]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => henergy y) hN
  have hweighted (k : ℕ) (hk : k ≤ R^2) :
      (graphVerticalPerimeter f (S.product I) (k : ℤ))^2 / (k : ℝ)^2 ≤
        N * ∑ y ∈ I, verticalTerm (U y) k := by
    have hb := div_le_div_of_nonneg_right (hpoint k hk) (sq_nonneg (k : ℝ))
    simpa only [verticalTerm,Finset.sum_div,mul_div_assoc] using hb
  have hslicebound (y : ℤ) (hy : y ∈ I) :
      (∑ k ∈ Finset.Ioc 0 (R^2), verticalTerm (U y) k) ≤
        147456 * (wordBallCard 1 (21*R) : ℝ) * L^2 := by
    have hglobal := finite_vertical_hilbert (U y) (0 : Fin 1) (R^2)
    have he (h : Point 1) (s : Letter 1) (hh : h ∈ wordBall 1 (21*R+1))
        (hhs : h*s.value ∈ wordBall 1 (21*R+1)) :
        ‖(f (h*s.value) y : ℝ)-(f h y : ℝ)‖ ≤ L := by
      simpa only [Real.norm_eq_abs] using hedge y hy h s hh hhs
    have hx := localized_horizontal_energy_le hR (le_refl (21*R+1))
      (fun h => (f h y : ℝ)) hL he (Letter.xPos (0 : Fin 1))
    have hy' := localized_horizontal_energy_le hR (le_refl (21*R+1))
      (fun h => (f h y : ℝ)) hL he (Letter.yPos (0 : Fin 1))
    change differenceEnergy (X (0 : Fin 1) 1) (U y) ≤ _ at hx
    change differenceEnergy (Y (0 : Fin 1) 1) (U y) ≤ _ at hy'
    nlinarith only [hglobal,hx,hy']
  calc
    _ ≤ ∑ k ∈ Finset.Ioc 0 (R^2), N * ∑ y ∈ I, verticalTerm (U y) k :=
      Finset.sum_le_sum fun k hk => hweighted k (Finset.mem_Ioc.mp hk).2
    _ = N * ∑ y ∈ I, ∑ k ∈ Finset.Ioc 0 (R^2), verticalTerm (U y) k := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ N * ∑ _y ∈ I, 147456 * (wordBallCard 1 (21*R) : ℝ) * L^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => hslicebound y hy) hN
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,N,Nat.cast_mul,S,ballFinset_card]
      ring

/-- Genuine intrinsic-word-slope graph perimeter bound. Its graph
regularity input contains no vertical or perimeter inequality. -/
theorem intrinsic_word_graph_vertical_bound {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1)
    {f : Point 1 → ℤ → ℤ} (hf : HasWordIntrinsicSlope lam f)
    (I : Finset ℤ) {R : ℕ} (hR : 1 ≤ R) :
    (∑ k ∈ Finset.Ioc 0 (R^2),
      (graphVerticalPerimeter f ((ballFinset 1 R).product I) (k : ℤ))^2 / (k : ℝ)^2) ≤
      147456 * (wordBallCard 1 R : ℝ) * (wordBallCard 1 (21*R) : ℝ) * (I.card : ℝ)^2 *
        (lam/(1-lam))^2 := by
  apply local_graph_vertical_slice_bound f I hR (div_nonneg hlam0 (sub_pos.mpr hlam).le)
  intro y hy h s hh hhs
  exact intrinsic_slope_slice_edge_bound hlam hf h y s

#print axioms local_graph_vertical_slice_bound
#print axioms intrinsic_word_graph_vertical_bound

end
end RicciVerification.L1Perimeter
