module

public import RicciVerification.L1FiniteDilations
public import RicciVerification.L1CutHorizontal
public import RicciVerification.L1DilationCover

/-! True axis estimates and central-band coverage for the actual finite
scalar L1 dilation map. The final source-family assembly will discharge
these helpers' actual intrinsic-mass and central-band bounds using the
already constructed source graphs. No endpoint result is asserted here. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

lemma heisenbergDilation_x (s t : ℝ) :
    heisenbergDilation s (heisenbergX (0 : Fin 1) t) = heisenbergX (0 : Fin 1) (s*t) := by
  apply HeisenbergPoint.ext
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [heisenbergDilation,heisenbergX,hi]
  · funext i
    simp [heisenbergDilation,heisenbergX]
  · simp [heisenbergDilation,heisenbergX]
lemma heisenbergDilation_y (s t : ℝ) :
    heisenbergDilation s (heisenbergY (0 : Fin 1) t) = heisenbergY (0 : Fin 1) (s*t) := by
  apply HeisenbergPoint.ext
  · funext i
    simp [heisenbergDilation,heisenbergY]
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [heisenbergDilation,heisenbergY,hi]
  · simp [heisenbergDilation,heisenbergY]
lemma heisenbergDilation_z (s t : ℝ) :
    heisenbergDilation s (heisenbergZ 1 t) = heisenbergZ 1 (s^2*t) := by
  apply HeisenbergPoint.ext <;> simp [heisenbergDilation,heisenbergZ]
lemma heisenbergZ_neg_as_inv (t : ℝ) :
    heisenbergZ 1 (-t) = heisenbergInv (heisenbergZ 1 t) := by
  apply HeisenbergPoint.ext <;> simp [heisenbergInv,heisenbergZ]

def dilationScaleMass {J : ℕ} (scales : Fin J → ℝ) : ℝ := ∑ j : Fin J, |scales j|
lemma dilationScaleMass_nonneg {J : ℕ} (scales : Fin J → ℝ) : 0 ≤ dilationScaleMass scales :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma finiteDilationMap_norm_inv {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (g : HeisenbergPoint 1) :
    ‖finiteDilationMap ψ hψ hB scales (heisenbergInv g)‖ = ‖finiteDilationMap ψ hψ hB scales g‖ := by
  rw [finiteDilationMap_norm_eq_sum,finiteDilationMap_norm_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [heisenbergDilation_inv_eq,graphMap_norm_inv]

lemma finiteDilationMap_z_norm_abs {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (t : ℝ) :
    ‖finiteDilationMap ψ hψ hB scales (heisenbergZ 1 t)‖ =
      ‖finiteDilationMap ψ hψ hB scales (heisenbergZ 1 |t|)‖ := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · have hb := finiteDilationMap_norm_inv ψ hψ hB scales (heisenbergZ 1 (-t))
    rw [←heisenbergZ_neg_as_inv,neg_neg] at hb
    simpa only [abs_of_neg (lt_of_not_ge ht)] using hb

lemma finiteDilationMap_norm_mul_le {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (g h : HeisenbergPoint 1) :
    ‖finiteDilationMap ψ hψ hB scales (heisenbergMul g h)‖ ≤
      ‖finiteDilationMap ψ hψ hB scales g‖+‖finiteDilationMap ψ hψ hB scales h‖ := by
  rw [finiteDilationMap_norm_eq_sum,finiteDilationMap_norm_eq_sum,finiteDilationMap_norm_eq_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [heisenbergDilation_mul]
  exact graphMap_norm_mul_le ψ hψ hB _ _

lemma finiteDilationMap_x_bound {J : ℕ} (ψ : CompactGraph) {B : ℝ}
    (hB : ∀ q : Circle × Circle, |torusGraph ψ q| ≤ B) (scales : Fin J → ℝ) (t : ℝ) :
    ‖finiteDilationMap (torusGraph ψ) (torusGraph_continuous ψ).measurable hB scales
      (heisenbergX (0 : Fin 1) t)‖ ≤ dilationScaleMass scales*torusIntrinsicMass ψ*|t| := by
  rw [finiteDilationMap_norm_eq_sum]
  calc
    _ ≤ ∑ j : Fin J, |scales j*t| * torusIntrinsicMass ψ := by
      apply Finset.sum_le_sum
      intro j _
      rw [heisenbergDilation_x]
      exact graphMap_x_norm_bound ψ hB
    _ = _ := by
      simp_rw [abs_mul]
      unfold dilationScaleMass
      rw [←Finset.sum_mul,←Finset.sum_mul]
      ring

lemma finiteDilationMap_y_norm {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) (t : ℝ) :
    ‖finiteDilationMap ψ hψ hB scales (heisenbergY (0 : Fin 1) t)‖ = dilationScaleMass scales*|t| := by
  rw [finiteDilationMap_norm_eq_sum]
  simp_rw [heisenbergDilation_y,graphMap_norm_y ψ hψ hB,abs_mul]
  exact (Finset.sum_mul _ _ _).symm

lemma sqrt_abs_scale_sq (s t : ℝ) : Real.sqrt |s^2*t| = |s| *Real.sqrt |t| := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg s),Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq_eq_abs]

lemma finiteDilationMap_z_upper {J : ℕ} (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) (scales : Fin J → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hz : ∀ t : ℝ, ‖graphMap ψ hψ hB (heisenbergZ 1 t)‖ ≤ K*Real.sqrt |t|)
    (t : ℝ) : ‖finiteDilationMap ψ hψ hB scales (heisenbergZ 1 t)‖ ≤
      dilationScaleMass scales*K*Real.sqrt |t| := by
  rw [finiteDilationMap_norm_eq_sum]
  calc
    _ ≤ ∑ j : Fin J, K*(|scales j| *Real.sqrt |t|) := by
      apply Finset.sum_le_sum
      intro j _
      rw [heisenbergDilation_z]
      have hb := hz ((scales j)^2*t)
      rw [sqrt_abs_scale_sq (scales j) t] at hb
      exact hb
    _ = _ := by
      unfold dilationScaleMass
      simp_rw [show ∀ j : Fin J, K*(|scales j| *Real.sqrt |t|) = |scales j| *(K*Real.sqrt |t|) by intro j;ring]
      rw [←Finset.sum_mul]
      ring

/-- Genuine finite-dilation central lower bound over the whole covered
range. The component lower estimate is used only on the exact band
proved to be hit by the actual finite net. -/
theorem finiteDilationMap_central_net_lower (ψ : Circle × Circle → ℝ) (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ q, |ψ q| ≤ B) {a r η : ℝ} (ha : 0 < a) (hr : 1 < r) (hη : 1 < η)
    (hηsq : η^2 ≤ (5/4 : ℝ)) (J N : ℕ) (hJ : r ≤ η^J)
    (hband : ∀ (i : ℕ) (t : ℝ), i < N →
      (2/5 : ℝ)/(a^2*(r^2)^i) ≤ t → t ≤ (1/2 : ℝ)/(a^2*(r^2)^i) →
      (1/1152 : ℝ)*(1/(a^2*r^i)) ≤ ‖graphMap ψ hψ hB (heisenbergZ 1 t)‖)
    {t : ℝ} (ht : 0 < t) (hmax : a^2*t ≤ (2/5 : ℝ))
    (hmin : (2/5 : ℝ)/(r^2)^N < a^2*t) :
    (1/(1152*a))*Real.sqrt t ≤
      ‖finiteDilationMap ψ hψ hB (fun j : Fin (J+1) => η^j.val) (heisenbergZ 1 t)‖ := by
  have hr0 : 0 < r := by linarith
  have hη0 : 0 < η := by linarith
  have ha2 : 0 < a^2 := sq_pos_of_pos ha
  obtain ⟨i,hi,k,hk,hlo,hhi⟩ := finite_geometric_central_cover hr hη hηsq J N hJ
    (mul_pos ha2 ht) hmax hmin
  let j : Fin (J+1) := ⟨k,by omega⟩
  let s : ℝ := η^k
  let τ : ℝ := s^2*t
  have hgi : 0 < (r^2)^i := pow_pos (sq_pos_of_pos hr0) i
  have hden : 0 < a^2*(r^2)^i := mul_pos ha2 hgi
  have htlo : (2/5 : ℝ)/(a^2*(r^2)^i) ≤ τ := by
    apply (div_le_iff₀ hden).2
    have hh := (div_le_iff₀ hgi).1 hlo
    dsimp [τ,s]
    nlinarith only [hh]
  have hthi : τ ≤ (1/2 : ℝ)/(a^2*(r^2)^i) := by
    apply (le_div_iff₀ hden).2
    have hh := (le_div_iff₀ hgi).1 hhi
    dsimp [τ,s]
    nlinarith only [hh]
  have hs : 1 ≤ s := one_le_pow₀ hη.le
  have htτ : t ≤ τ := by dsimp [τ];nlinarith [sq_nonneg (s-1)]
  have htupper : t ≤ 1/(a^2*(r^2)^i) :=
    htτ.trans (hthi.trans ((div_le_div_iff_of_pos_right hden).2 (by norm_num)))
  have hroot : Real.sqrt t ≤ 1/(a*r^i) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have he : (1/(a*r^i))^2 = 1/(a^2*(r^2)^i) := by
      rw [←pow_sq_comm]
      field_simp [ha.ne',hr0.ne'] <;> ring
    rwa [he]
  have hsmall : (1/(1152*a))*Real.sqrt t ≤ (1/1152 : ℝ)*(1/(a^2*r^i)) := by
    have hh := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 1/(1152*a) by positivity)
    exact hh.trans_eq (by field_simp [ha.ne',hr0.ne'] <;> ring)
  have hc := hband i τ hi htlo hthi
  have hsum : ‖graphMap ψ hψ hB (heisenbergZ 1 τ)‖ ≤
      ‖finiteDilationMap ψ hψ hB (fun j : Fin (J+1) => η^j.val) (heisenbergZ 1 t)‖ := by
    rw [finiteDilationMap_norm_eq_sum]
    have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun l : Fin (J+1) => ‖graphMap ψ hψ hB
        (heisenbergDilation (η^l.val) (heisenbergZ 1 t))‖)
      (fun l _ => norm_nonneg _) (Finset.mem_univ j)
    simpa only [heisenbergDilation_z,j,τ,s] using hh
  exact hsmall.trans (hc.trans hsum)

#print axioms finiteDilationMap_norm_mul_le
#print axioms finiteDilationMap_x_bound
#print axioms finiteDilationMap_y_norm
#print axioms finiteDilationMap_z_upper
#print axioms finiteDilationMap_central_net_lower

end
end RicciVerification.L1Endpoint
