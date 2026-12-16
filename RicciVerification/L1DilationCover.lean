module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Genuine finite geometric coverage of the central shift bands. A
fixed finite list of positive dilation scales, depending only on the
absolute source rho, covers every central scale between two actual
insertion scales. This replaces continuous dilation averaging without
any loss depending on alpha, the stage count or a configuration size. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace RicciVerification.L1Endpoint
noncomputable section

lemma pow_sq_comm (a : ℝ) (i : ℕ) : (a^i)^2 = (a^2)^i := by
  rw [←pow_mul,←pow_mul,Nat.mul_comm]

/-- A finite dilation net genuinely meets a whole source central band.
All scale selection and its uniform finite index bound are proved. -/
theorem finite_geometric_central_cover {r η u : ℝ} (hr : 1 < r) (hη : 1 < η)
    (hηsq : η^2 ≤ (5/4 : ℝ)) (J n : ℕ) (hJ : r ≤ η^J)
    (hu : 0 < u) (hmax : u ≤ (2/5 : ℝ)) (hmin : (2/5 : ℝ)/(r^2)^n < u) :
    ∃ i : ℕ, i < n ∧ ∃ k : ℕ, k ≤ J ∧
      (2/5 : ℝ)/(r^2)^i ≤ (η^k)^2*u ∧
        (η^k)^2*u ≤ (1/2 : ℝ)/(r^2)^i := by
  have hr0 : 0 < r := by linarith
  have hη0 : 0 < η := by linarith
  let g : ℝ := r^2
  let b : ℝ := η^2
  let x : ℝ := (2/5 : ℝ)/u
  have hg1 : 1 < g := by dsimp [g];nlinarith
  have hb1 : 1 < b := by dsimp [b];nlinarith
  have hx : 1 ≤ x := (le_div_iff₀ hu).2 (by simpa only [one_mul] using hmax)
  have hgN : 0 < g^n := pow_pos (by dsimp [g];positivity) n
  have hxN : x < g^n := by
    apply (div_lt_iff₀ hu).2
    have hh := (div_lt_iff₀ hgN).1 hmin
    nlinarith only [hh]
  obtain ⟨i,hi,hnext⟩ := exists_nat_pow_near hx hg1
  have hin : i < n := by
    by_contra hn
    have hp : g^n ≤ g^i := pow_le_pow_right₀ hg1.le (show n ≤ i by omega)
    exact (not_lt_of_ge (hp.trans hi)) hxN
  have hgi : 0 < g^i := pow_pos (lt_trans zero_lt_one hg1) i
  let v : ℝ := x/g^i
  have hv : 1 ≤ v := (le_div_iff₀ hgi).2 (by simpa only [one_mul] using hi)
  have hvg : v < g := by
    apply (div_lt_iff₀ hgi).2
    have hh : x < g^i*g := by simpa only [pow_succ] using hnext
    nlinarith only [hh]
  have hJ2 : g ≤ b^J := by
    change r^2 ≤ (η^2)^J
    rw [←pow_sq_comm]
    have hp : 0 ≤ η^J := (pow_pos hη0 J).le
    nlinarith only [hJ,hr0,hp]
  have hvJ : v < b^J := hvg.trans_le hJ2
  obtain ⟨j,hj,hjnext⟩ := exists_nat_pow_near hv hb1
  have hjJ : j < J := by
    by_contra hn
    have hp : b^J ≤ b^j := pow_le_pow_right₀ hb1.le (show J ≤ j by omega)
    exact (not_lt_of_ge (hp.trans hj)) hvJ
  let k := j+1
  have hk : k ≤ J := by dsimp [k];omega
  have hxu : x*u = (2/5 : ℝ) := by dsimp [x];field_simp [hu.ne']
  have hlow : (2/5 : ℝ)/g^i ≤ b^k*u := by
    apply (div_le_iff₀ hgi).2
    have hh := (div_lt_iff₀ hgi).1 hjnext
    have hm := mul_lt_mul_of_pos_right hh hu
    rw [hxu] at hm
    nlinarith only [hm]
  have hupp0 : b^k*u*g^i ≤ (2/5 : ℝ)*b := by
    have hh := (le_div_iff₀ hgi).1 hj
    have hm := mul_le_mul_of_nonneg_right hh (mul_nonneg (lt_trans zero_lt_one hb1).le hu.le)
    calc
      _ = (b^j*g^i)*(b*u) := by dsimp [k];rw [pow_succ];ring
      _ ≤ x*(b*u) := hm
      _ = (2/5 : ℝ)*b := by rw [show x*(b*u) = (x*u)*b by ring,hxu]
  have hupp : b^k*u ≤ (1/2 : ℝ)/g^i := by
    apply (le_div_iff₀ hgi).2
    exact hupp0.trans (by dsimp [b];nlinarith only [hηsq])
  refine ⟨i,hin,k,hk,?_,?_⟩
  · simpa only [g,b,←pow_sq_comm] using hlow
  · simpa only [g,b,←pow_sq_comm] using hupp

/-- A suitable finite net exists for each absolute source rho. -/
theorem exists_endpoint_dilation_net {r : ℝ} (hr : 1 < r) :
    ∃ J : ℕ, 0 < J ∧ r ≤ ((11/10 : ℝ)^J) := by
  obtain ⟨j,_,hj⟩ := exists_nat_pow_near hr.le (by norm_num : (1 : ℝ) < 11/10)
  exact ⟨j+1,by omega,hj.le⟩

#print axioms finite_geometric_central_cover
#print axioms exists_endpoint_dilation_net

end
end RicciVerification.L1Endpoint
