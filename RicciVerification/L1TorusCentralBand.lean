module

public import RicciVerification.L1SourceCentralBand
public import RicciVerification.L1TorusIntegration
public import RicciVerification.L1TorusPeakArea
public import RicciVerification.L1TorusHeight

/-! Genuine integrated central oscillation of the actual periodic source
graph. Actual nonlast peak patches have uniform positive area and both
representatives stay in the true fundamental square. The actual Haar
integral is identified with the actual restricted Lebesgue integral.
No periodic oscillation or cut embedding estimate is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped NNReal ContDiff BigOperators ENNReal
namespace RicciVerification.L1Endpoint
noncomputable section

/-- Actual unit-torus central oscillation on a positive-width band at every source
scale, uniform in all later finite stages. Alpha≥2 ensures at least two
vertical rows, while rho and all constants are independent of alpha. -/
theorem sourceTorusOscillation_band_lower (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hα2 : 2 ≤ α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2)
    (hsmall : 14*C/(ρ : ℝ) ≤ Real.log (4/3 : ℝ)) (hlarge : 14*C+8 ≤ (ρ : ℝ))
    {i n : ℕ} (hin : i+1 ≤ n) {t : ℝ}
    (htlo : (2/5 : ℝ)*(1/((α^2*ρ^(2*i) : ℕ) : ℝ)) ≤ t)
    (hthi : t ≤ (1/((α^2*ρ^(2*i) : ℕ) : ℝ))/2) :
    (1/1152 : ℝ)*(1/((α : ℝ)^2*(ρ : ℝ)^i)) ≤
      torusCentralOscillation (sourceGraph α ρ hα hρ n) t := by
  classical
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  let ψ := sourceGraph α ρ hα hρ i
  let φ := sourceGraph α ρ hα hρ n
  let N := ρ^i
  let M := α^2*ρ^(2*i)
  let A : ℝ := 1/((α : ℝ)^2*(ρ : ℝ)^i)
  let U := gridNonlastPeakUnion ψ N M
  let D : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  let G : ℝ × ℝ → ℝ := fun q => |graphPeriodize φ (q.1,q.2+t)-graphPeriodize φ q|
  let K : ℝ≥0 := ⟨sourceLipScale C ρ i,sourceLipScale_nonneg hC ρ i⟩
  have hN : 0 < N := pow_pos hρ i
  have hM : 0 < M := mul_pos (pow_pos hα 2) (pow_pos hρ (2*i))
  have hM2 : 2 ≤ M := by
    have hs : 2 ≤ α^2 := by nlinarith
    have hp : 1 ≤ ρ^(2*i) := Nat.succ_le_of_lt (pow_pos hρ (2*i))
    dsimp [M]
    nlinarith
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hψ := sourceGraph_lipschitz C hC hβx hβz α ρ hα hρ hρ2 hscale i
  have hsize : (K : ℝ)*(1/(N : ℝ)) ≤ Real.log 2 := by
    rw [mul_one_div]
    change sourceLipScale C ρ i/((ρ^i : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow,sourceLipScale_div C hρ]
    exact hscale
  have harea : (1/576 : ℝ) ≤ ((volume : Measure (ℝ × ℝ)) U).toReal :=
    gridNonlastPeakUnion_area_lower ψ hN hM2 (K := K) hψ hsize
  have hU : MeasurableSet U := gridNonlastPeakUnion_measurable ψ N M
  have hD : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hsub0 : U ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := gridNonlastPeakUnion_subset_unit ψ hN hM
  have hsub : U ⊆ D := fun q hq =>
    ⟨⟨(hsub0 hq).1.1,(hsub0 hq).1.2.le⟩,⟨(hsub0 hq).2.1,(hsub0 hq).2.2.le⟩⟩
  have hvolD : (volume : Measure (ℝ × ℝ)) D = 1 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    norm_num [D]
  have hfiniteU : (volume : Measure (ℝ × ℝ)) U ≠ (⊤ : ℝ≥0∞) := by
    apply ne_of_lt
    exact (measure_mono hsub).trans_lt (by rw [hvolD];simp)
  have hi : Integrable (U.indicator (fun _ : ℝ × ℝ => A/2)) :=
    (integrableOn_const hfiniteU).integrable_indicator hU
  have hper (q : ℝ × ℝ) : |graphPeriodize φ q| ≤ 2/(α : ℝ)^2 := by
    rw [graphPeriodize_eq_fract]
    exact sourceGraph_height α ρ hα hρ hρ2 n _
  have hGC : Continuous G := by
    exact (((graphPeriodize_contDiff φ).continuous.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
        (graphPeriodize_contDiff φ).continuous).abs
  have hd : IntegrableOn G D := by
    have hc : IntegrableOn (fun _ : ℝ × ℝ => 4/(α : ℝ)^2) D := integrableOn_const (by rw [hvolD];norm_num)
    apply hc.mono' hGC.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro q
    change ‖|graphPeriodize φ (q.1,q.2+t)-graphPeriodize φ q|‖ ≤ _
    rw [Real.norm_eq_abs,abs_abs]
    have ht := norm_sub_le (graphPeriodize φ (q.1,q.2+t)) (graphPeriodize φ q)
    simp only [Real.norm_eq_abs] at ht
    have h1 := hper (q.1,q.2+t)
    have h2 := hper q
    exact ht.trans ((add_le_add h1 h2).trans_eq (by ring))
  have hb : (∫ q : ℝ × ℝ in D, U.indicator (fun _ => A/2) q) ≤ ∫ q : ℝ × ℝ in D, G q := by
    apply integral_mono hi.integrableOn hd
    intro q
    by_cases hq : q ∈ U
    · rw [Set.indicator_of_mem hq]
      obtain ⟨ij,hij⟩ := Set.mem_iUnion.mp hq
      have hh := sourceTorusGraph_peak_band_contrast C hC hβx hβz α ρ hα hρ hρ2 hscale hsmall hlarge
        hin htlo hthi (nonlastPeakIndex N M ij) (nonlastPeakIndex_row N M ij) hij
      rw [torusGraph_coe,torusGraph_coe] at hh
      change A/2 ≤ |graphPeriodize φ (q.1,q.2+t)-graphPeriodize φ q|
      calc
        _ = (1/2 : ℝ)*A := by ring
        _ ≤ graphPeriodize φ q-graphPeriodize φ (q.1,q.2+t) := hh
        _ ≤ |graphPeriodize φ q-graphPeriodize φ (q.1,q.2+t)| := le_abs_self _
        _ = _ := abs_sub_comm _ _
    · rw [Set.indicator_of_notMem hq]
      exact abs_nonneg _
  have heTotal : (∫ q : ℝ × ℝ in D, U.indicator (fun _ => A/2) q) =
      ∫ q : ℝ × ℝ, U.indicator (fun _ => A/2) q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq =>
      Set.indicator_of_notMem (fun hu => hq (hsub hu)) _)
  rw [heTotal,integral_indicator hU,integral_const] at hb
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul] at hb
  change (1/1152 : ℝ)*A ≤ torusCentralOscillation φ t
  rw [torusCentralOscillation_unit_square]
  change (1/1152 : ℝ)*A ≤ ∫ q : ℝ × ℝ in D, G q
  calc
    _ = (1/576 : ℝ)*(A/2) := by ring
    _ ≤ ((volume : Measure (ℝ × ℝ)) U).toReal*(A/2) := mul_le_mul_of_nonneg_right harea (by positivity)
    _ ≤ _ := hb

#print axioms sourceTorusOscillation_band_lower

end
end RicciVerification.L1Endpoint
