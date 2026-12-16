module

public import RicciVerification.L1LocalDirectionEnergy
public import RicciVerification.L1RegularBoxCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The finite microscopic vertical band is paid by actual local source energy.

Author: primary Codex AI. This reuses the actual central-word construction in
LatticePaths, the separately credited local word-energy proof, actual local
cut-vector norm identity and original SourceRegularThrough upper clause.
Canonical nonnegative finite sums, casts, norm arithmetic and proof-producing
order/ring interfaces retain the pinned Lean/Mathlib Apache 2.0 notices.

For ALL actual finite cuts and any edge-start set T contained in a true
radius-R word ball, shifts k<=q^2 have an actual word of length <=8q+2.
Their entire finite weighted local profile has norm <=q*(8q+2) times actual
horizontal energy at radius R+8q+2. Original regularity pays that energy
with its ORIGINAL horizon. If 8q+2<=R, the result is the explicit fifth-power
bound 32*q*(8q+2)*B^5*R^5. No fine-band limit, large-scale corona bound or
all-cut NY theorem is asserted. Empty sets, zero q/K and arbitrary original
cut support are retained; the cut is not truncated before its energy is
computed. The containment T subset word ball and the displayed horizon are
actual hypotheses, not automatic claims about a source coordinate box. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option Elab.async false
open scoped BigOperators
namespace RicciVerification.L1MicroscopicVerticalBand
noncomputable section
open Lattice L1Perimeter
attribute [local instance] Classical.propDecidable

theorem local_perimeter_mono {m : ℕ} (A T U : Finset (Point m))
    (hTU : T⊆U) (g : Point m) :
    rightLocalCutPerimeter A T g≤rightLocalCutPerimeter A U g :=
  Finset.sum_le_sum_of_subset_of_nonneg hTU (fun _ _ _ => abs_nonneg _)

theorem local_perimeter_word_energy {m L : ℕ} (A T : Finset (Point m))
    (a : Point m) (R : ℕ) (hT : T⊆leftWordBall a R) (g : Point m)
    (hg : g∈wordBall m L) :
    rightLocalCutPerimeter A T g≤(L : ℝ)*leftHorizontalEnergy (cutIndicator A) a (R+L) := by
  have h := left_wordBall_sum_norm_le (cutIndicator A) a R hg
  have he : rightLocalCutPerimeter A (leftWordBall a R) g≤
      (L : ℝ)*leftHorizontalEnergy (cutIndicator A) a (R+L) := by
    simpa only [rightLocalCutPerimeter,Real.norm_eq_abs] using h
  exact (local_perimeter_mono A T (leftWordBall a R) hT g).trans he

theorem microscopic_perimeter_energy (A T : Finset (Point 2))
    (a : Point 2) (R q : ℕ) (hT : T⊆leftWordBall a R) {k : ℕ} (hk : k≤q^2) :
    rightLocalCutPerimeter A T (central 2 (k : ℤ))≤
      ((8*q+2 : ℕ) : ℝ)*leftHorizontalEnergy (cutIndicator A) a (R+(8*q+2)) :=
  local_perimeter_word_energy A T a R hT (central 2 (k : ℤ))
    (central_nat_mem_wordBall (0 : Fin 2) k q hk)

theorem microscopic_vector_energy (A T : Finset (Point 2))
    (a : Point 2) (R q K : ℕ) (hT : T⊆leftWordBall a R) (hK : K≤q^2) :
    ‖localCutVerticalVector A T K‖≤(q : ℝ)*((8*q+2 : ℕ) : ℝ)*
      leftHorizontalEnergy (cutIndicator A) a (R+(8*q+2)) := by
  let Q : ℝ := ((8*q+2 : ℕ) : ℝ)*
    leftHorizontalEnergy (cutIndicator A) a (R+(8*q+2))
  have hE : 0≤leftHorizontalEnergy (cutIndicator A) a (R+(8*q+2)) := by
    rw [leftHorizontalEnergy_eq]
    exact wordHorizontalEnergy_nonneg _ _
  have hQ : 0≤Q := mul_nonneg (Nat.cast_nonneg _) hE
  have hpoint (k : ℕ) (hk : k∈Finset.Ioc 0 K) :
      (rightLocalCutPerimeter A T (central 2 (k : ℤ)))^2/(k : ℝ)^2≤Q^2 := by
    have hk0 : 0<k := (Finset.mem_Ioc.mp hk).1
    have hkn : k≤q^2 := (Finset.mem_Ioc.mp hk).2.trans hK
    have hp : rightLocalCutPerimeter A T (central 2 (k : ℤ))≤Q :=
      microscopic_perimeter_energy A T a R q hT hkn
    have hs := pow_le_pow_left₀ (rightLocalCutPerimeter_nonneg A T (central 2 (k : ℤ))) hp 2
    have hk1 : (1 : ℝ)≤k := by exact_mod_cast hk0
    have hd : (0 : ℝ)<(k : ℝ)^2 := by positivity
    calc
      _ ≤ Q^2/(k : ℝ)^2 := div_le_div_of_nonneg_right hs hd.le
      _ ≤ Q^2 := by
        apply (div_le_iff₀ hd).mpr
        have hk2 : (1 : ℝ)≤(k : ℝ)^2 := by nlinarith only [hk1]
        have hm := mul_le_mul_of_nonneg_left hk2 (sq_nonneg Q)
        simpa only [mul_one] using hm
  have hsum : ‖localCutVerticalVector A T K‖^2≤(K : ℝ)*Q^2 := by
    rw [localCutVerticalVector_norm_sq]
    calc
      _ ≤ ∑_k∈Finset.Ioc 0 K,Q^2 := Finset.sum_le_sum (fun k hk => hpoint k hk)
      _=(K : ℝ)*Q^2 := by simp
  have hcast : (K : ℝ)≤(q : ℝ)^2 := by exact_mod_cast hK
  have hprod := mul_le_mul_of_nonneg_right hcast (sq_nonneg Q)
  have hnonneg : 0≤(q : ℝ)*Q := mul_nonneg (Nat.cast_nonneg q) hQ
  have hnorm : ‖localCutVerticalVector A T K‖≤(q : ℝ)*Q := by
    nlinarith only [hsum,hprod,hnonneg,norm_nonneg (localCutVerticalVector A T K)]
  simpa only [Q,mul_assoc] using hnorm

theorem regular_microscopic_vector {A T : Finset (Point 2)} {B N R q K : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2)
    (hT : T⊆leftWordBall a R) (hK : K≤q^2) (hN : R+(8*q+2)≤N) :
    ‖localCutVerticalVector A T K‖≤(q : ℝ)*((8*q+2 : ℕ) : ℝ)*
      (B : ℝ)^5*((R+(8*q+2) : ℕ) : ℝ)^5 := by
  have h := microscopic_vector_energy A T a R q K hT hK
  have he := hreg.2.2.1 a (R+(8*q+2)) (by omega) hN
  have hm := mul_le_mul_of_nonneg_left he
    (by positivity : 0≤(q : ℝ)*((8*q+2 : ℕ) : ℝ))
  exact h.trans (by simpa only [mul_assoc] using hm)

theorem regular_microscopic_radius_five {A T : Finset (Point 2)} {B N R q K : ℕ}
    (hreg : SourceRegularThrough A B N) (a : Point 2)
    (hT : T⊆leftWordBall a R) (hK : K≤q^2) (hsmall : 8*q+2≤R) (hN : 2*R≤N) :
    ‖localCutVerticalVector A T K‖≤32*(q : ℝ)*((8*q+2 : ℕ) : ℝ)*
      (B : ℝ)^5*(R : ℝ)^5 := by
  have h := regular_microscopic_vector hreg a hT hK (show R+(8*q+2)≤N by omega)
  have hc : (((R+(8*q+2) : ℕ) : ℝ))^5≤(2*(R : ℝ))^5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show R+(8*q+2)≤2*R by omega)) 5
  have hm := mul_le_mul_of_nonneg_left hc
    (by positivity : 0≤(q : ℝ)*((8*q+2 : ℕ) : ℝ)*(B : ℝ)^5)
  exact h.trans (hm.trans_eq (by ring))

end
end RicciVerification.L1MicroscopicVerticalBand

#print axioms RicciVerification.L1MicroscopicVerticalBand.local_perimeter_mono
#print axioms RicciVerification.L1MicroscopicVerticalBand.local_perimeter_word_energy
#print axioms RicciVerification.L1MicroscopicVerticalBand.microscopic_perimeter_energy
#print axioms RicciVerification.L1MicroscopicVerticalBand.microscopic_vector_energy
#print axioms RicciVerification.L1MicroscopicVerticalBand.regular_microscopic_vector
#print axioms RicciVerification.L1MicroscopicVerticalBand.regular_microscopic_radius_five
