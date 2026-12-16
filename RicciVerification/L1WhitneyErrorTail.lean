module

public import RicciVerification.L1WhitneyBoundaryMass
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Actual stopping-distance exclusion of fine error bands and paid tails.
Author: primary Codex AI. The actual source word metric, central words,
finite stopping minimum and variable boundary packing are reused unchanged
with their separately recorded authorship. The exact inverse-square tail is
Mathlib.Analysis.PSeries.sum_Ioo_inv_sq_le (Yury Kudryashov,2020,Apache2).
Canonical finite sums, Euclidean norm identities, casts and kernel algebra
retain pinned Lean/Mathlib notices; no numerical native trust is used.
An error ball near a region scale cannot contribute below its own squared
assigned radius: this is DERIVED from the actual stopping minimum, source
word triangle and central-word construction, for a sufficiently large fixed
kappa. The finite inverse-square envelope therefore has norm bounded by a
fixed multiple of radius^5. Actual variable-radius boundary packing sums
these costs. The error-support cover, scale bands and original horizon are
explicit; this is the graph-error ingredient, not a completed NY assembly. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1WhitneyErrorTail
noncomputable section
open Lattice L1Perimeter L1NestedInnerCells L1CoherentStoppingHierarchy
open L1CoherentStoppingDistance L1CommonRegionCellGeometry L1WhitneyBoundaryMass
attribute [local instance] Classical.propDecidable

theorem error_intersection_forces_cutoff (nodes : Finset CellTag) (v : CellTag)
    (hv : v∈nodes) (x q : Point 2) (H E kappa k : ℕ)
    (hkappa : 2*(16*(H+1)+E+10)+1≤kappa)
    (hrad : 1≤radiusKappa kappa nodes q)
    (hband : (innerRadius v.1/16)^2<k)
    (hx : x∈leftWordBall v.2 (H*innerRadius v.1))
    (herror : x∈leftWordBall q (E*(radiusKappa kappa nodes q+1)) ∨
      x*central 2 (k : ℤ)∈leftWordBall q (E*(radiusKappa kappa nodes q+1))) :
    (radiusKappa kappa nodes q+1)^2≤k := by
  let r := radiusKappa kappa nodes q
  let t := r+1
  let sigma := innerRadius v.1
  let C := 16*(H+1)+E+10
  have hκ : 2*C+1≤kappa := hkappa
  have hr : 1≤r := hrad
  by_contra hnot
  have hkt : k<t^2 := Nat.lt_of_not_ge hnot
  have hsigdiv : sigma/16<t := by
    by_contra hn
    have hpow := Nat.pow_le_pow_left (show t≤sigma/16 by omega) 2
    exact (not_lt_of_ge hpow) (hband.trans hkt)
  have hsig : sigma<16*t := by omega
  have hqX : wordDistance q x≤(E+10)*t := by
    rcases herror with h0 | h1
    · have h := (wordDistance_le_iff q x _).mpr h0
      change wordDistance q x≤E*t at h
      nlinarith only [h]
    · have h1' : wordDistance q (x*central 2 (k : ℤ))≤E*t :=
        (wordDistance_le_iff q _ _).mpr h1
      have hc : wordDistance x (x*central 2 (k : ℤ))≤8*t+2 := by
        apply (wordDistance_le_iff x _ _).mpr
        apply (mem_leftWordBall x _).mpr
        simpa only [inv_mul_cancel_left] using
          central_nat_mem_wordBall (0 : Fin 2) k t hkt.le
      have htri := wordDistance_triangle q (x*central 2 (k : ℤ)) x
      rw [wordDistance_symm (x*central 2 (k : ℤ)) x] at htri
      nlinarith only [h1',hc,htri,show 1≤t by dsimp only [t];omega]
  have hxv : wordDistance x v.2≤H*sigma := by
    rw [wordDistance_symm x v.2]
    exact (wordDistance_le_iff v.2 x _).mpr hx
  have htri := wordDistance_triangle q x v.2
  have hd := stoppingDistance_le_cost nodes q v hv
  change stoppingDistance nodes q≤wordDistance q v.2+sigma at hd
  have hsigmul := Nat.mul_lt_mul_of_pos_left hsig (show 0<H+1 by omega)
  have hup : stoppingDistance nodes q<C*(r+1) := by
    dsimp only [C,t] at hqX hsigmul ⊢
    nlinarith only [hqX,hxv,htri,hd,hsigmul]
  have hfloor : kappa*r≤stoppingDistance nodes q :=
    Nat.mul_div_le (stoppingDistance nodes q) kappa
  have hmult := Nat.mul_le_mul_right r hκ
  nlinarith only [hup,hfloor,hmult,hr]

def tailVector (C : ℝ) (L K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k => if L<k.val+1 then C/((k.val+1 : ℕ) : ℝ) else 0)

theorem tailVector_norm_sq (C : ℝ) (L K : ℕ) :
    ‖tailVector C L K‖^2=∑k∈Finset.Ioc L K,C^2/(k : ℝ)^2 := by
  let u : ℕ → ℝ := fun k => if L<k then (C/(k : ℝ))^2 else 0
  have hterm (k : Fin K) : ‖tailVector C L K k‖^2=u (k.val+1) := by
    simp only [tailVector,PiLp.toLp_apply]
    dsimp only [u]
    split_ifs <;> simp [Real.norm_eq_abs,div_pow,sq_abs]
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [hterm]
  have hsum : (∑k : Fin K,u (k.val+1))=∑k∈Finset.Ioc 0 K,u k := by
    clear hterm
    rw [←Finset.sum_range (fun k => u (k+1))]
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ,ih,Finset.sum_Ioc_succ_top (Nat.zero_le K)]
  rw [hsum]
  change (∑k∈Finset.Ioc 0 K,if L<k then (C/(k : ℝ))^2 else 0)=_
  rw [←Finset.sum_filter]
  have he : (Finset.Ioc 0 K).filter (fun k => L<k)=Finset.Ioc L K := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    omega
  rw [he]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_pow]

theorem tailVector_inverse_square (C : ℝ) (L K : ℕ) :
    ‖tailVector C L K‖^2≤C^2*(2/((L : ℝ)+1)) := by
  rw [tailVector_norm_sq]
  have he : Finset.Ioc L K=Finset.Ioo L (K+1) := by
    ext k
    simp only [Finset.mem_Ioc,Finset.mem_Ioo]
    omega
  calc
    _=C^2*(∑k∈Finset.Ioc L K,((k : ℝ)^2)⁻¹) := by
      simp only [Finset.mul_sum,div_eq_mul_inv]
    _≤C^2*(2/((L : ℝ)+1)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le L (K+1)) (sq_nonneg _)

theorem tailVector_radius_bound (C : ℝ) (hC : 0≤C) {r : ℕ} (hr : 1≤r) (K : ℕ) :
    ‖tailVector C (r^2-1) K‖≤2*C/(r : ℝ) := by
  have h := tailVector_inverse_square C (r^2-1) K
  have he : (r^2-1)+1=r^2 := Nat.sub_add_cancel (by nlinarith only [hr])
  have hden : (((r^2-1 : ℕ) : ℝ)+1)=(r : ℝ)^2 := by exact_mod_cast he
  rw [hden] at h
  have hr0 : (0 : ℝ)<r := by exact_mod_cast hr
  have hdiv : ‖tailVector C (r^2-1) K‖^2≤(C^2*2)/(r : ℝ)^2 := by
    calc
      _≤C^2*(2/(r : ℝ)^2) := h
      _=_ := by ring
  have hm := (le_div_iff₀ (sq_pos_of_pos hr0)).mp hdiv
  apply (le_div_iff₀ hr0).mpr
  have hn := norm_nonneg (tailVector C (r^2-1) K)
  have hs : (‖tailVector C (r^2-1) K‖*(r : ℝ))^2≤(2*C)^2 := by
    nlinarith only [hm,sq_nonneg C]
  exact (sq_le_sq₀ (mul_nonneg hn hr0.le) (by positivity : 0≤2*C)).mp hs

/-- An actual error ball has a radius-five tail envelope at its paid cutoff. -/
theorem ball_error_tail (E r K : ℕ) (hE : 1≤E) (hr : 1≤r) :
    ‖tailVector (2*(wordBallCard 2 (E*r) : ℝ)) (r^2-1) K‖≤
      972*(E : ℝ)^6*(r : ℝ)^5 := by
  have h := tailVector_radius_bound (2*(wordBallCard 2 (E*r) : ℝ)) (by positivity) hr K
  have hc : (wordBallCard 2 (E*r) : ℝ)≤243*(E : ℝ)^6*(r : ℝ)^6 := by
    have hn := wordBallCard_upper_power 2 (E*r) (by nlinarith)
    norm_num only [show 2*2+1=5 by omega,show 2*2+2=6 by omega,
      show (3 : ℕ)^5=243 by norm_num] at hn
    exact_mod_cast (hn.trans_eq (by ring))
  have hr0 : (0 : ℝ)<r := by exact_mod_cast hr
  apply h.trans
  apply (div_le_iff₀ hr0).mpr
  nlinarith only [hc]

end
end RicciVerification.L1WhitneyErrorTail

#print axioms RicciVerification.L1WhitneyErrorTail.error_intersection_forces_cutoff
#print axioms RicciVerification.L1WhitneyErrorTail.tailVector
#print axioms RicciVerification.L1WhitneyErrorTail.tailVector_norm_sq
#print axioms RicciVerification.L1WhitneyErrorTail.tailVector_inverse_square
#print axioms RicciVerification.L1WhitneyErrorTail.tailVector_radius_bound
#print axioms RicciVerification.L1WhitneyErrorTail.ball_error_tail
