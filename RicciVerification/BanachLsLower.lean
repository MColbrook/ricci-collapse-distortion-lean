module

public import RicciVerification.BanachLpQuadratic
public import RicciVerification.BanachLpConvexity

/-! Full sharp scalar Ls lower profile for every finite 1<s<infinity.
The original norm and arbitrary underlying measure space are retained.
The low-s branch uses the proved power-two modulus, the middle branch
reuses genuine Clarkson, and the zero-exponent branch uses D>=1 for the
actual nontrivial configuration. L1 endpoints are separate obligations. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open MeasureTheory
open scoped ENNReal ContDiff Manifold
namespace RicciVerification.BanachSubmission
noncomputable section

open BanachVertical

def sharpLsLowerConstant (s : ℝ≥0∞) : ℝ :=
  if s.toReal ≤ 2 then banachObstructionConstant 2 ((s.toReal-1)/16)
  else if s.toReal < 4 then banachObstructionConstant s.toReal (clarksonPowerConstant s.toReal)
  else 1

theorem sharpLsLowerConstant_pos {s : ℝ≥0∞} (hs1 : 1 < s.toReal) :
    0 < sharpLsLowerConstant s := by
  unfold sharpLsLowerConstant
  split_ifs with h2 h4
  · exact banachObstructionConstant_pos (by linarith)
  · exact banachObstructionConstant_pos (clarksonPowerConstant_pos (by linarith))
  · norm_num

/-- Distortion is at least one for every actual finite configuration,
independently of target geometry, with every supplied paper metric. -/
theorem source_finite_distortion_ge_one {E : Type*} [NormedAddCommGroup E]
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) (∞ : ℕ∞ω)
      (Cartesian.Space p m)
      (fun z : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) z))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d)
    (f : {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      z = LatticeData.dilatedPoint p n h} → E) {D a : ℝ} (ha : 0 < a)
    (hmap : ∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
      ‖f y-f x‖ ≤ D * a * @dist (Cartesian.Space p m) d.toDist x.val y.val) : 1 ≤ D := by
  obtain ⟨_,hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  let toSource : HilbertVertical.orbitConfiguration p m n →
      {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
        z = LatticeData.dilatedPoint p n h} := fun x =>
    ⟨x.val, by rw [LatticeData.configuration_eq_actual]; exact x.property⟩
  let f' : HilbertVertical.orbitConfiguration p m n → E := fun x => f (toSource x)
  apply HilbertVertical.orbit_embedding_distortion_ge_one hp hm hn
    (HilbertVertical.configurationLift f') ha
  intro h hh k hk
  simpa only [HilbertVertical.configurationLift_apply f' h hh,
    HilbertVertical.configurationLift_apply f' k hk,HilbertVertical.orbitDistance,
    HilbertVertical.orbitElement] using
    hmap (toSource (HilbertVertical.orbitElement h hh))
      (toSource (HilbertVertical.orbitElement k hk))

/-- Exact source exponent max(0,1/max(2,s)-1/4), for arbitrary real scalar
Ls spaces, every map on the literal finite coordinate set, all n>=2,
both m=1,2, all p>=9, and any supplied exact paper metric. -/
theorem source_finite_ls_lower {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs1 : 1 < s.toReal) (hsTop : s ≠ (∞ : ℝ≥0∞))
    {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2) (hn : 2 ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) (∞ : ℕ∞ω)
      (Cartesian.Space p m)
      (fun z : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) z))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d)
    (f : {z : Cartesian.Space p m | ∃ h ∈ LatticeData.wordBall m n,
      z = LatticeData.dilatedPoint p n h} → Lp ℝ s μ) {D a : ℝ} (ha : 0 < a)
    (hmap : ∀ x y, a * @dist (Cartesian.Space p m) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
      ‖f y-f x‖ ≤ D * a * @dist (Cartesian.Space p m) d.toDist x.val y.val) :
    sharpLsLowerConstant s *
      Real.log (n : ℝ)^(max 0 (1/max 2 s.toReal-(1 : ℝ)/4)) ≤ D := by
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz,ENNReal.toReal_zero] at hs1
    linarith
  by_cases h2 : s.toReal ≤ 2
  · have hκ : 0 < (s.toReal-1)/16 := by linarith
    have hP := lp_hasQuadraticPowerConvexity (V := ℝ) μ hs0 hsTop hs1 h2
    have hMod := (source_modulus_iff_powerConvexity (E := Lp ℝ s μ)
      (q := 2) (κ := (s.toReal-1)/16) (by norm_num) hκ.le).mpr hP
    have hb := source_finite_banach_lower (by norm_num : (2 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) < 4) hκ hMod hp hm hn g d hg f ha hmap
    have hβ : max 0 (1/max 2 s.toReal-(1 : ℝ)/4) = (1 : ℝ)/4 := by
      rw [max_eq_left h2]
      norm_num
    rw [sharpLsLowerConstant,if_pos h2,hβ]
    convert hb using 1 <;> norm_num
  · by_cases h4 : s.toReal < 4
    · have hq : 2 ≤ s.toReal := by linarith
      have hsENN : (2 : ℝ≥0∞) ≤ s := by
        apply (ENNReal.toReal_le_toReal (by norm_num) hsTop).mp
        simpa using hq
      have hP := scalarLp_hasPowerConvexity (𝕜 := ℝ) μ hsENN hsTop
      have hκ := clarksonPowerConstant_pos (show 0 < s.toReal by linarith)
      have hMod := (source_modulus_iff_powerConvexity (E := Lp ℝ s μ)
        (q := s.toReal) (κ := clarksonPowerConstant s.toReal) (by linarith) hκ.le).mpr hP
      have hb := source_finite_banach_lower hq h4 hκ hMod hp hm hn g d hg f ha hmap
      have hpos : 0 ≤ 1/s.toReal-(1 : ℝ)/4 := by
        have hh : (1 : ℝ)/4 ≤ 1/s.toReal :=
          (div_le_div_iff₀ (by norm_num) (by linarith : 0 < s.toReal)).mpr (by linarith)
        linarith
      have hβ : max 0 (1/max 2 s.toReal-(1 : ℝ)/4) = 1/s.toReal-(1 : ℝ)/4 := by
        rw [max_eq_right hq,max_eq_right hpos]
      simpa only [sharpLsLowerConstant,if_neg h2,if_pos h4,hβ] using hb
    · have hq : 4 ≤ s.toReal := by linarith
      have hD1 := source_finite_distortion_ge_one hp hm hn g d hg f ha hmap
      have hnonpos : 1/s.toReal-(1 : ℝ)/4 ≤ 0 := by
        have hh : 1/s.toReal ≤ (1 : ℝ)/4 :=
          (div_le_div_iff₀ (by linarith : 0 < s.toReal) (by norm_num)).mpr (by linarith)
        linarith
      have hβ : max 0 (1/max 2 s.toReal-(1 : ℝ)/4) = 0 := by
        rw [max_eq_right (show 2 ≤ s.toReal by linarith),max_eq_left hnonpos]
      simpa only [sharpLsLowerConstant,if_neg h2,if_neg h4,hβ,Real.rpow_zero,one_mul] using hD1

#print axioms sharpLsLowerConstant_pos
#print axioms source_finite_distortion_ge_one
#print axioms source_finite_ls_lower

end
end RicciVerification.BanachSubmission
