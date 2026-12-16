module

public import RicciVerification.HilbertDistortion
public import RicciVerification.L1WordPoincare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Auxiliary local-NY to finite-distortion reduction in the actual H5 source.

Author: source_inventory Codex AI. This new core is explicitly CONDITIONAL
on LocalNYBound; it does not assert that an arbitrary normed target has that
property. A separate actual L1 wrapper must discharge it from the proved
arbitrary-measure source endpoint. The author is excluded from independent
body review and discloses prior NY/CK strategy, actual source phase/model,
coherent-region and selected-pivot work.

The sum over actual source points occurs BEFORE the square. Central pair
separation gives card(B_R)^2*a^2 times the harmonic sum, while the actual
horizontal energy is bounded by eight signed generators times card(B_21R).
Checked source growth cancels the true positive ball cardinalities. There
is no Hilbert assumption on this target. All finite energy endpoints stay
in the actual word ball n by 21R+1<=n; extension by zero introduces no
assumption about points outside that finite domain.

The metric part reuses the actual dilated-orbit letter/central estimates,
the actual positive-pair distortion bound and the checked logarithmic
sourceEpsilon identity. It retains p>=9, m=2, every n>=2, every map on the
literal finite configuration and an arbitrary positive common scale.
All source distances explicitly select the constructed Riemannian metric.

Root's HilbertDistortion proof supplies the unchanged source geometry,
harmonic/logarithmic comparison and the algebraic pattern adapted below;
the L1 sum-before-square argument is new. Reuse retains the separate actual
L1 coarea/localization proof. Canonical finite sums, L2 norm identities,
ordered squares, harmonic bounds, real powers and fields retain pinned
Lean/Mathlib contributors and Apache 2.0 attribution, including Arend
Mellendijk's harmonic-bound source. No canonical code is copied or changed.
No L1, quasi-isometry, snowflake, corona or full-paper conclusion is claimed
by an undisclosed assumption in this auxiliary file.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option Elab.async false
open scoped BigOperators
universe u
namespace RicciVerification.L1FiniteDistortionCore
noncomputable section
open Lattice L1Perimeter HilbertVertical Cartesian Cartesian.Orbit
attribute [local instance] Classical.propDecidable
variable {E : Type u} [NormedAddCommGroup E]

def localVerticalVector (F : Point 2→E) (R K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k =>
    (∑h∈wordBallFinset 2 R,‖F (h*central 2 ((k.val+1 : ℕ) : ℤ))-F h‖)/
      ((k.val+1 : ℕ) : ℝ))

theorem localVerticalVector_norm_sq (F : Point 2→E) (R K : ℕ) :
    ‖localVerticalVector F R K‖^2=
      ∑k∈Finset.Ioc 0 K,
        (∑h∈wordBallFinset 2 R,‖F (h*central 2 (k : ℤ))-F h‖)^2/(k : ℝ)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [localVerticalVector,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,div_pow]
  let w (k : ℕ) := (∑h∈wordBallFinset 2 R,‖F (h*central 2 (k : ℤ))-F h‖)^2/(k : ℝ)^2
  change (∑k : Fin K,w (k.val+1))=∑k∈Finset.Ioc 0 K,w k
  rw [←Finset.sum_range (fun k => w (k+1))]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ,ih,Finset.sum_Ioc_succ_top (Nat.zero_le K)]

/-- Auxiliary analytic supplier. Final L1 theorems must instantiate it. -/
def LocalNYBound (E : Type u) [NormedAddCommGroup E] (C : ℝ) : Prop :=
  ∀(F : Point 2→E)(R K : ℕ),1≤R → K≤R^2 →
    ‖localVerticalVector F R K‖≤C*wordHorizontalEnergy F (21*R)

theorem horizontal_energy_bound (F : Point 2→E) {n R : ℕ}
    (hRn : 21*R+1≤n) (b : ℝ)
    (hedge : ∀(h : Point 2)(s : Letter 2),h∈wordBall 2 n →
      h*s.value∈wordBall 2 n → ‖F (h*s.value)-F h‖≤b) :
    wordHorizontalEnergy F (21*R)≤8*(wordBallCard 2 (21*R) : ℝ)*b := by
  unfold wordHorizontalEnergy
  calc
    _≤∑h∈wordBallFinset 2 (21*R),∑_s : Letter 2,b := by
      apply Finset.sum_le_sum
      intro h hh
      apply Finset.sum_le_sum
      intro s _
      have hh' := (mem_wordBallFinset h).mp hh
      exact hedge h s (wordBall_mono (by omega) hh')
        (wordBall_mono hRn (mul_mem_wordBall hh' (letter_mem_wordBall s)))
    _=_ := by
      simp only [Finset.sum_const,Finset.card_univ,
        show Fintype.card (Letter 2)=8 by decide,nsmul_eq_mul,wordBallFinset_card]
      ring

theorem vertical_harmonic_lower (F : Point 2→E) (R K : ℕ)
    (a : ℝ) (ha : 0≤a)
    (hsep : ∀k∈Finset.Ioc 0 K,∀h∈wordBall 2 R,
      a*Real.sqrt (k : ℝ)≤‖F (h*central 2 (k : ℤ))-F h‖) :
    (wordBallCard 2 R : ℝ)^2*a^2*(∑k∈Finset.Ioc 0 K,1/(k : ℝ))≤
      ‖localVerticalVector F R K‖^2 := by
  have hpoint (k : ℕ) (hk : k∈Finset.Ioc 0 K) :
      (wordBallCard 2 R : ℝ)^2*a^2/(k : ℝ)≤
        (∑h∈wordBallFinset 2 R,‖F (h*central 2 (k : ℤ))-F h‖)^2/(k : ℝ)^2 := by
    have hkpos : (0 : ℝ)<k := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
    have hs : (wordBallCard 2 R : ℝ)*a*Real.sqrt (k : ℝ)≤
        ∑h∈wordBallFinset 2 R,‖F (h*central 2 (k : ℤ))-F h‖ := by
      calc
        _=∑_h∈wordBallFinset 2 R,a*Real.sqrt (k : ℝ) := by
          simp only [Finset.sum_const,nsmul_eq_mul,wordBallFinset_card]
          ring
        _≤_ := Finset.sum_le_sum (fun h hh => hsep k hk h ((mem_wordBallFinset h).mp hh))
    have hs0 : 0≤(wordBallCard 2 R : ℝ)*a*Real.sqrt (k : ℝ) := by positivity
    have hsq := pow_le_pow_left₀ hs0 hs 2
    have he : (wordBallCard 2 R : ℝ)^2*a^2/(k : ℝ)=
        ((wordBallCard 2 R : ℝ)*a*Real.sqrt (k : ℝ))^2/(k : ℝ)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hkpos.le]
      field_simp [hkpos.ne']
      <;> ring
    rw [he]
    exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
  rw [localVerticalVector_norm_sq]
  calc
    _=∑k∈Finset.Ioc 0 K,(wordBallCard 2 R : ℝ)^2*a^2/(k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _≤_ := Finset.sum_le_sum hpoint

def localizationConstant (C : ℝ) : ℝ := (8*C*(ballRatioConstant : ℝ))^2

theorem localizationConstant_nonneg (C : ℝ) : 0≤localizationConstant C := sq_nonneg _

theorem finite_localization_inequality {C : ℝ}
    (hC : 0≤C) (hNY : LocalNYBound E C) {n R : ℕ}
    (hR : 1≤R) (hRn : 21*R+1≤n) (F : Point 2→E)
    (b a : ℝ) (hb : 0≤b) (ha : 0≤a)
    (hedge : ∀(h : Point 2)(s : Letter 2),h∈wordBall 2 n →
      h*s.value∈wordBall 2 n → ‖F (h*s.value)-F h‖≤b)
    (hsep : ∀k∈Finset.Ioc 0 (R^2),∀h∈wordBall 2 R,
      a*Real.sqrt (k : ℝ)≤‖F (h*central 2 (k : ℤ))-F h‖) :
    a^2*(∑k∈Finset.Ioc 0 (R^2),1/(k : ℝ))≤localizationConstant C*b^2 := by
  have hlow := vertical_harmonic_lower F R (R^2) a ha hsep
  have hupper := hNY F R (R^2) hR le_rfl
  have he := horizontal_energy_bound F hRn b hedge
  have hratio : (wordBallCard 2 (21*R) : ℝ)≤
      (ballRatioConstant : ℝ)*(wordBallCard 2 R : ℝ) := by
    exact_mod_cast wordBallCard_twentyOne (Or.inr rfl) hR
  have hmul := mul_le_mul_of_nonneg_left hratio
    (by positivity : (0 : ℝ)≤C*8*b)
  have hup : ‖localVerticalVector F R (R^2)‖≤
      (8*C*(ballRatioConstant : ℝ))*(wordBallCard 2 R : ℝ)*b := by
    have he' := mul_le_mul_of_nonneg_left he hC
    exact hupper.trans (he'.trans (by nlinarith only [hmul]))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hup 2
  have hcard : (0 : ℝ)<wordBallCard 2 R := by exact_mod_cast wordBallCard_pos 2 R
  have hcancel : (wordBallCard 2 R : ℝ)^2*
      (a^2*(∑k∈Finset.Ioc 0 (R^2),1/(k : ℝ)))≤
        (wordBallCard 2 R : ℝ)^2*(localizationConstant C*b^2) := by
    calc
      _=(wordBallCard 2 R : ℝ)^2*a^2*(∑k∈Finset.Ioc 0 (R^2),1/(k : ℝ)) := by ring
      _≤‖localVerticalVector F R (R^2)‖^2 := hlow
      _≤((8*C*(ballRatioConstant : ℝ))*(wordBallCard 2 R : ℝ)*b)^2 := hsq
      _=_ := by unfold localizationConstant;ring
  exact le_of_mul_le_mul_left hcancel (sq_pos_of_pos hcard)

def metricLocalizationConstant (C : ℝ) : ℝ :=
  localizationConstant C*(240000 : ℝ)^2

theorem metricLocalizationConstant_nonneg (C : ℝ) : 0≤metricLocalizationConstant C := by
  unfold metricLocalizationConstant
  exact mul_nonneg (localizationConstant_nonneg C) (sq_nonneg _)

theorem actual_embedding_harmonic_bound {C : ℝ}
    (hC : 0≤C) (hNY : LocalNYBound E C)
    {p n R : ℕ} (hp : 9≤p) (hn : 2≤n) (hR : 1≤R) (hRn : 21*R+1≤n)
    (F : Point 2→E) {D s : ℝ} (hD : 0≤D) (hs : 0<s)
    (hmap : ∀h∈wordBall 2 n,∀k∈wordBall 2 n,
      s*orbitDistance p n h k≤‖F k-F h‖ ∧
        ‖F k-F h‖≤D*s*orbitDistance p n h k) :
    (sourceEpsilon n)^2*(∑k∈Finset.Ioc 0 (R^2),1/(k : ℝ))≤
      metricLocalizationConstant C*D^2 := by
  have hA := sourceA_pos hn
  have hE := sourceEpsilon_pos hn
  have hedge (h : Point 2) (l : Letter 2) (hh : h∈wordBall 2 n)
      (hhl : h*l.value∈wordBall 2 n) : ‖F (h*l.value)-F h‖≤8*D*s*sourceA n := by
    have he := (hmap h hh (h*l.value) hhl).2
    have hd := mul_le_mul_of_nonneg_left
      (orbitDistance_letter_le hp (Or.inr rfl) hn h l hh hhl) (by positivity : 0≤D*s)
    nlinarith only [he,hd]
  have hsep (k : ℕ) (hk : k∈Finset.Ioc 0 (R^2)) (h : Point 2)
      (hh : h∈wordBall 2 R) :
      (s*sourceA n*sourceEpsilon n/30000)*Real.sqrt (k : ℝ)≤
        ‖F (h*central 2 (k : ℤ))-F h‖ := by
    have hh' := wordBall_mono (show R≤n by omega) hh
    have hhk := wordBall_mono (show 11*R≤n by omega)
      (central_pair_in_inner_ball (0 : Fin 2) hR hh (Finset.mem_Ioc.mp hk).2)
    have he := (hmap h hh' (h*Z 2 (k : ℤ)) hhk).1
    have hd := mul_le_mul_of_nonneg_left
      (orbitDistance_central_ge hp (Or.inr rfl) hn (0 : Fin 2) hR hRn hh
        (Finset.mem_Ioc.mp hk).2) hs.le
    change _≤‖F (h*Z 2 (k : ℤ))-F h‖
    nlinarith only [he,hd]
  have hloc := finite_localization_inequality hC hNY hR hRn F
    (8*D*s*sourceA n) (s*sourceA n*sourceEpsilon n/30000) (by positivity) (by positivity) hedge hsep
  have hscaled := mul_le_mul_of_nonneg_left hloc (by norm_num : (0 : ℝ)≤30000^2)
  have hcancel : (s*sourceA n)^2*
      ((sourceEpsilon n)^2*(∑k∈Finset.Ioc 0 (R^2),1/(k : ℝ)))≤
        (s*sourceA n)^2*(metricLocalizationConstant C*D^2) := by
    convert hscaled using 1 <;> (try unfold metricLocalizationConstant) <;> ring
  exact le_of_mul_le_mul_left hcancel (sq_pos_of_pos (mul_pos hs hA))

def obstructionConstant (C : ℝ) : ℝ := 1/(8+Real.sqrt (metricLocalizationConstant C))

theorem obstructionConstant_pos (C : ℝ) : 0<obstructionConstant C := by
  unfold obstructionConstant
  positivity

theorem distortion_lower_on_indices {C : ℝ}
    (hC : 0≤C) (hNY : LocalNYBound E C)
    {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    (F : Point 2→E) {D s : ℝ} (hs : 0<s)
    (hmap : ∀h∈wordBall 2 n,∀k∈wordBall 2 n,
      s*orbitDistance p n h k≤‖F k-F h‖ ∧
        ‖F k-F h‖≤D*s*orbitDistance p n h k) :
    obstructionConstant C*Real.log (n : ℝ)^((1 : ℝ)/4)≤D := by
  have hD1 := orbit_embedding_distortion_ge_one hp (Or.inr rfl) hn F hs hmap
  have hD : 0≤D := by linarith only [hD1]
  have hlog := log_nat_pos hn
  have hroot := Real.sqrt_nonneg (metricLocalizationConstant C)
  have hK : 0<8+Real.sqrt (metricLocalizationConstant C) := by positivity
  have hq : 0≤Real.log (n : ℝ)^((1 : ℝ)/4) := Real.rpow_nonneg hlog.le _
  rw [obstructionConstant,one_div,mul_comm,←div_eq_mul_inv]
  apply (div_le_iff₀ hK).mpr
  by_cases hnlarge : 4096≤n
  · have hR : 1≤n/32 := by omega
    have hRn : 21*(n/32)+1≤n := by omega
    have hbound := actual_embedding_harmonic_bound hC hNY hp hn hR hRn F hD hs hmap
    have hharm := mul_le_mul_of_nonneg_left (harmonic_floor_square_ge_log hnlarge)
      (sq_nonneg (sourceEpsilon n))
    rw [source_epsilon_square_log hn] at hharm
    have hpower : (Real.log (n : ℝ)^((1 : ℝ)/4))^2=Real.log (n : ℝ)^((1 : ℝ)/2) := by
      rw [←Real.rpow_mul_natCast hlog.le]
      norm_num
    have hsquare := Real.sq_sqrt (metricLocalizationConstant_nonneg C)
    have hmul : 0≤Real.sqrt (metricLocalizationConstant C)*D := mul_nonneg hroot hD
    have hqbound : Real.log (n : ℝ)^((1 : ℝ)/4)≤Real.sqrt (metricLocalizationConstant C)*D := by
      apply (sq_le_sq₀ hq hmul).mp
      rw [hpower,mul_pow,hsquare]
      exact hharm.trans hbound
    nlinarith only [hqbound,hD1]
  · have hnsmall : (n : ℝ)≤4096 := by exact_mod_cast (show n≤4096 by omega)
    have hlogsmall : Real.log (n : ℝ)≤4096 := by
      have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ)<n by exact_mod_cast (show 0<n by omega))
      linarith only [hu,hnsmall]
    have hpow := Real.rpow_le_rpow hlog.le hlogsmall (by norm_num : (0 : ℝ)≤1/4)
    have hfour : (4096 : ℝ)^((1 : ℝ)/4)=8 := by
      convert Real.pow_rpow_inv_natCast (x:=(8 : ℝ)) (n:=4) (by norm_num) (by decide) using 1 <;> norm_num
    rw [hfour] at hpow
    have hnonneg : 0≤Real.sqrt (metricLocalizationConstant C)*D := mul_nonneg hroot hD
    nlinarith only [hpow,hD1,hnonneg]

/-- Conditional-core finite-subtype theorem. The actual L1 leaf discharges
LocalNYBound and has no residual analytic hypothesis. -/
theorem source_distortion_lower {C : ℝ}
    (hC : 0≤C) (hNY : LocalNYBound E C)
    {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    (f : orbitConfiguration p 2 n→E) {D s : ℝ} (hs : 0<s)
    (hmap : ∀x y : orbitConfiguration p 2 n,
      s * @dist (Space p 2) (cartesianMetricSpace p 2).toDist x.val y.val≤‖f y-f x‖ ∧
        ‖f y-f x‖≤D*s * @dist (Space p 2) (cartesianMetricSpace p 2).toDist x.val y.val) :
    obstructionConstant C*Real.log (n : ℝ)^((1 : ℝ)/4)≤D := by
  apply distortion_lower_on_indices hC hNY hp hn (configurationLift f) hs
  intro h hh k hk
  simpa only [configurationLift_apply f h hh,configurationLift_apply f k hk,orbitDistance,orbitElement]
    using hmap (orbitElement h hh) (orbitElement k hk)

end
end RicciVerification.L1FiniteDistortionCore
end

#print axioms RicciVerification.L1FiniteDistortionCore.localVerticalVector
#print axioms RicciVerification.L1FiniteDistortionCore.localVerticalVector_norm_sq
#print axioms RicciVerification.L1FiniteDistortionCore.LocalNYBound
#print axioms RicciVerification.L1FiniteDistortionCore.horizontal_energy_bound
#print axioms RicciVerification.L1FiniteDistortionCore.vertical_harmonic_lower
#print axioms RicciVerification.L1FiniteDistortionCore.localizationConstant
#print axioms RicciVerification.L1FiniteDistortionCore.localizationConstant_nonneg
#print axioms RicciVerification.L1FiniteDistortionCore.finite_localization_inequality
#print axioms RicciVerification.L1FiniteDistortionCore.metricLocalizationConstant
#print axioms RicciVerification.L1FiniteDistortionCore.metricLocalizationConstant_nonneg
#print axioms RicciVerification.L1FiniteDistortionCore.actual_embedding_harmonic_bound
#print axioms RicciVerification.L1FiniteDistortionCore.obstructionConstant
#print axioms RicciVerification.L1FiniteDistortionCore.obstructionConstant_pos
#print axioms RicciVerification.L1FiniteDistortionCore.distortion_lower_on_indices
#print axioms RicciVerification.L1FiniteDistortionCore.source_distortion_lower
