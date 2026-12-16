module

public import RicciVerification.L1SourcePairing

/-! Genuine uniform intrinsic L2 energy of the actual finite source
graphs. Actual zero-mean cell almost orthogonality is summed against a
proved geometric series; actual square integrability and the energy
recurrence are discharged. No graph energy conclusion is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped NNReal ContDiff BigOperators
namespace RicciVerification.L1Endpoint
noncomputable section

lemma sourceGraph_intrinsicDerivative_integrable (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) :
    Integrable (graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i)) := by
  have he : graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) =
      fun q => ∑ j ∈ Finset.range i, sourceStageIncrement α ρ hα hρ j q := by
    funext q
    exact sourceGraph_intrinsicDerivative_sum α ρ hα hρ i q
  rw [he]
  exact integrable_finsetSum _ (fun j _ => sourceStageIncrement_integrable α ρ hα hρ j)

lemma sourceGraph_intrinsicDerivative_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) (q : ℝ × ℝ) :
    |graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) q| ≤
      (i : ℝ)*(15*C/(α : ℝ)^2) := by
  rw [sourceGraph_intrinsicDerivative_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range i, |sourceStageIncrement α ρ hα hρ j q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range i, 15*C/(α : ℝ)^2 :=
      Finset.sum_le_sum (fun j _ => sourceStageIncrement_bound C hC hβx hβz α ρ hα hρ hρ2 hscale j q)
    _ = _ := by simp

lemma sourceGraph_intrinsicDerivative_sq_integrable (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) :
    Integrable (fun q => (graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) q)^2) := by
  let f := graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i)
  let B : ℝ := (i : ℝ)*(15*C/(α : ℝ)^2)
  have hf : Integrable f := sourceGraph_intrinsicDerivative_integrable α ρ hα hρ i
  have hd : Integrable (fun q => B*‖f q‖) := hf.norm.const_mul B
  apply hd.mono' (hf.aestronglyMeasurable.pow 2)
  apply Filter.Eventually.of_forall
  intro q
  have hh := mul_le_mul_of_nonneg_right
    (sourceGraph_intrinsicDerivative_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i q) (abs_nonneg (f q))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  change (f q)^2 ≤ B*|f q|
  nlinarith only [hh,sq_abs (f q)]

lemma sourceIntrinsicStagePairing_integrable (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) :
    Integrable (fun q => graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (sourceGraph α ρ hα hρ i) q*sourceStageIncrement α ρ hα hρ i q) := by
  have he : (fun q => graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (sourceGraph α ρ hα hρ i) q*sourceStageIncrement α ρ hα hρ i q) =
      fun q => ∑ j ∈ Finset.range i, sourceStageIncrement α ρ hα hρ j q*sourceStageIncrement α ρ hα hρ i q := by
    funext q
    rw [sourceGraph_intrinsicDerivative_sum,Finset.sum_mul]
  rw [he]
  exact integrable_finsetSum _ (fun j _ => sourceStagePairing_integrable C hC hβx hβz α ρ hα hρ hρ2 hscale j i)

lemma linear_growth_ratio_sum_bound (ρ : ℕ) (hρ2 : 2 ≤ ρ) (i : ℕ) :
    (∑ j ∈ Finset.range i, (ρ : ℝ)^j/(ρ : ℝ)^i) ≤ 1 := by
  have hr2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ2
  have hr : (0 : ℝ) < ρ := by linarith
  induction i with
  | zero => simp
  | succ i ih =>
    have he : (∑ j ∈ Finset.range (i+1), (ρ : ℝ)^j/(ρ : ℝ)^(i+1)) =
        ((∑ j ∈ Finset.range i, (ρ : ℝ)^j/(ρ : ℝ)^i)+1)/(ρ : ℝ) := by
      simp_rw [←Finset.sum_div]
      rw [Finset.sum_range_succ,pow_succ]
      field_simp [hr.ne'] <;> ring
    rw [he]
    calc
      _ ≤ 2/(ρ : ℝ) := div_le_div_of_nonneg_right (by linarith) hr.le
      _ ≤ 1 := (div_le_one hr).2 hr2

/-- Actual cross term in the genuine source energy recurrence. -/
theorem sourceIntrinsicStagePairing_bound (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3) (i : ℕ) :
    |∫ q, graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (sourceGraph α ρ hα hρ i) q*sourceStageIncrement α ρ hα hρ i q| ≤ sourcePairingCoefficient C/(α : ℝ)^4 := by
  have hK : 0 ≤ sourcePairingCoefficient C/(α : ℝ)^4 := by unfold sourcePairingCoefficient;positivity
  have he : (fun q => graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
      (sourceGraph α ρ hα hρ i) q*sourceStageIncrement α ρ hα hρ i q) =
      fun q => ∑ j ∈ Finset.range i, sourceStageIncrement α ρ hα hρ j q*sourceStageIncrement α ρ hα hρ i q := by
    funext q
    rw [sourceGraph_intrinsicDerivative_sum,Finset.sum_mul]
  rw [he,integral_finsetSum _ (fun j _ => sourceStagePairing_integrable C hC hβx hβz α ρ hα hρ hρ2 hscale j i)]
  calc
    _ ≤ ∑ j ∈ Finset.range i, |∫ q, sourceStageIncrement α ρ hα hρ j q*sourceStageIncrement α ρ hα hρ i q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range i, (sourcePairingCoefficient C/(α : ℝ)^4)*((ρ : ℝ)^j/(ρ : ℝ)^i) :=
      Finset.sum_le_sum (fun j hj => sourceStagePairing_bound C hC hβx hβz hβzz hβxz hβxx
        α ρ hα hρ hρ2 hscale hρ3 (Nat.le_of_lt (Finset.mem_range.mp hj)))
    _ = (sourcePairingCoefficient C/(α : ℝ)^4)*(∑ j ∈ Finset.range i, (ρ : ℝ)^j/(ρ : ℝ)^i) := by rw [Finset.mul_sum]
    _ ≤ (sourcePairingCoefficient C/(α : ℝ)^4)*1 :=
      mul_le_mul_of_nonneg_left (linear_growth_ratio_sum_bound ρ hρ2 i) hK
    _ = _ := by ring

def sourceIntrinsicEnergy (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (i : ℕ) : ℝ :=
  ∫ q : ℝ × ℝ, (graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i) q)^2

def sourceEnergyCoefficient (C : ℝ) : ℝ := 225*C^2+2*sourcePairingCoefficient C

lemma sourceIntrinsicEnergy_step (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (i : ℕ) :
    sourceIntrinsicEnergy α ρ hα hρ (i+1) = sourceIntrinsicEnergy α ρ hα hρ i+
      2*(∫ q, graphIntrinsicDerivative (sourceGraph α ρ hα hρ i)
        (sourceGraph α ρ hα hρ i) q*sourceStageIncrement α ρ hα hρ i q)+
      (∫ q, (sourceStageIncrement α ρ hα hρ i q)^2) := by
  let I := graphIntrinsicDerivative (sourceGraph α ρ hα hρ i) (sourceGraph α ρ hα hρ i)
  let D := sourceStageIncrement α ρ hα hρ i
  have hI := sourceGraph_intrinsicDerivative_sq_integrable C hC hβx hβz α ρ hα hρ hρ2 hscale i
  have hD := sourceStageIncrement_sq_integrable C hC hβx hβz α ρ hα hρ hρ2 hscale i
  have hID := sourceIntrinsicStagePairing_integrable C hC hβx hβz α ρ hα hρ hρ2 hscale i
  have he : (fun q => (graphIntrinsicDerivative (sourceGraph α ρ hα hρ (i+1))
      (sourceGraph α ρ hα hρ (i+1)) q)^2) = fun q => (I q)^2+2*(I q*D q)+(D q)^2 := by
    funext q
    have hh := sourceStageIncrement_eq α ρ hα hρ i q
    change D q = _-I q at hh
    have hn : graphIntrinsicDerivative (sourceGraph α ρ hα hρ (i+1)) (sourceGraph α ρ hα hρ (i+1)) q = I q+D q := by linarith
    rw [hn]
    ring
  unfold sourceIntrinsicEnergy
  rw [he]
  change (∫ q, (I q)^2+2*(I q*D q)+(D q)^2) =
    (∫ q, (I q)^2)+2*(∫ q, I q*D q)+(∫ q, (D q)^2)
  rw [integral_add (f := fun q => (I q)^2+2*(I q*D q)) (g := fun q => (D q)^2)
    (hI.add (hID.const_mul 2)) hD,
    integral_add (f := fun q => (I q)^2) (g := fun q => 2*(I q*D q)) hI (hID.const_mul 2),
    integral_const_mul]

/-- The actual source energy grows at most linearly in its finite stage
count with factor alpha^-4, from proved actual almost orthogonality. -/
theorem sourceIntrinsicEnergy_growth (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3) (i : ℕ) :
    sourceIntrinsicEnergy α ρ hα hρ i ≤ (i : ℝ)*(sourceEnergyCoefficient C/(α : ℝ)^4) := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  induction i with
  | zero =>
    change (∫ q : ℝ × ℝ, (fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) q (intrinsicField _ q))^2) ≤ _
    simp [fderiv_const_apply]
  | succ i ih =>
    rw [sourceIntrinsicEnergy_step C hC hβx hβz α ρ hα hρ hρ2 hscale i]
    have hc := (le_abs_self _).trans (sourceIntrinsicStagePairing_bound C hC hβx hβz hβzz hβxz hβxx
      α ρ hα hρ hρ2 hscale hρ3 i)
    have hd := sourceStageIncrement_l2_bound C hC hβx hβz α ρ hα hρ hρ2 hscale i
    have he : (15*C/(α : ℝ)^2)^2 = 225*C^2/(α : ℝ)^4 := by field_simp [ha.ne'] <;> ring
    rw [he] at hd
    have hec : sourceEnergyCoefficient C/(α : ℝ)^4 =
        225*C^2/(α : ℝ)^4+2*(sourcePairingCoefficient C/(α : ℝ)^4) := by unfold sourceEnergyCoefficient;ring
    push_cast
    rw [hec] at ih ⊢
    linarith

/-- Actual intrinsic L2 energy is uniform through every stage i≤alpha⁴. -/
theorem sourceIntrinsicEnergy_uniform (C : ℝ) (hC : 0 ≤ C)
    (hβx : ∀ u, |fderiv ℝ baseBumpFunction u ((1 : ℝ),0)| ≤ C)
    (hβz : ∀ u, |graphVerticalDerivative baseBumpFunction u| ≤ C)
    (hβzz : ∀ u, |graphVerticalDerivative (graphVerticalDerivative baseBumpFunction) u| ≤ C)
    (hβxz : ∀ u, |baseBumpSecondPartial 0 1 u| ≤ C)
    (hβxx : ∀ u, |baseBumpSecondPartial 0 0 u| ≤ C)
    (α ρ : ℕ) (hα : 0 < α) (hρ : 0 < ρ) (hρ2 : 2 ≤ ρ)
    (hscale : 14*C/(ρ : ℝ) ≤ Real.log 2) (hρ3 : 2+8*C ≤ (ρ : ℝ)^3)
    {i : ℕ} (hi : i ≤ α^4) : sourceIntrinsicEnergy α ρ hα hρ i ≤ sourceEnergyCoefficient C := by
  have ha : (0 : ℝ) < α := by exact_mod_cast hα
  have hic : (i : ℝ) ≤ (α : ℝ)^4 := by exact_mod_cast hi
  have hK : 0 ≤ sourceEnergyCoefficient C/(α : ℝ)^4 := by unfold sourceEnergyCoefficient sourcePairingCoefficient;positivity
  calc
    _ ≤ (i : ℝ)*(sourceEnergyCoefficient C/(α : ℝ)^4) :=
      sourceIntrinsicEnergy_growth C hC hβx hβz hβzz hβxz hβxx α ρ hα hρ hρ2 hscale hρ3 i
    _ ≤ (α : ℝ)^4*(sourceEnergyCoefficient C/(α : ℝ)^4) := mul_le_mul_of_nonneg_right hic hK
    _ = _ := by field_simp [ha.ne']

#print axioms linear_growth_ratio_sum_bound
#print axioms sourceIntrinsicStagePairing_bound
#print axioms sourceIntrinsicEnergy_step
#print axioms sourceIntrinsicEnergy_growth
#print axioms sourceIntrinsicEnergy_uniform

end
end RicciVerification.L1Endpoint
