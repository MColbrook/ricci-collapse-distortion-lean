module

public import RicciVerification.PointedSmoothConvergence
import Mathlib.Tactic.Linarith

/-! Eventual injectivity of the actual pointed chart on an open
neighbourhood of any fixed compact Cartesian set. The native round pole
map and the exact finite Hopf period supply the proof. No injectivity,
chart exhaustion, inverse-map or ambient-distance hypothesis is assumed. -/
@[expose] public section
open Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Pointed
noncomputable section

 def chartBox {p m : ℕ} (R : ℝ) : Set (Cartesian.Space p m) :=
    {q | ‖firstLinear p m q‖ < R ∧ |(hopfCoordinates q).2| < R}

 theorem chartBox_isOpen (p m : ℕ) (R : ℝ) : IsOpen (@chartBox p m R) :=
  (isOpen_lt (firstLinear p m).continuous.norm continuous_const).inter
    (isOpen_lt (hopfCoordinates_contDiff p m).continuous.snd.abs continuous_const)

 theorem compact_subset_chartBox {p m : ℕ} {K : Set (Cartesian.Space p m)} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ chartBox R := by
  have hc : Continuous (fun q : Cartesian.Space p m =>
      max ‖firstLinear p m q‖ |(hopfCoordinates q).2|) :=
    (firstLinear p m).continuous.norm.max (hopfCoordinates_contDiff p m).continuous.snd.abs
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc.continuousOn
  let R : ℝ := max 1 (B+1)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro q hq
  have hb : max ‖firstLinear p m q‖ |(hopfCoordinates q).2| ≤ B := hB ⟨q,hq,rfl⟩
  have hBR : B < R := (lt_add_one B).trans_le (le_max_right _ _)
  exact ⟨(le_max_left _ _).trans_lt (hb.trans_lt hBR),
    (le_max_right _ _).trans_lt (hb.trans_lt hBR)⟩

 theorem sphereMap_eventually_injective_chartBox {p m : ℕ} {R : ℝ} (hR : 0 < R) :
    ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S,
      Set.InjOn (sphereMap p m S hS) (chartBox R) := by
  have hp : Tendsto (fun S : ℝ => Compact.κ S*(R-(-R))) atTop (𝓝 0) := by
    simpa only [zero_mul] using kappa_tendsto_zero.mul_const (R-(-R))
  have hr : Tendsto (fun S : ℝ => (Compact.κ S)^2*R) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0),zero_mul] using
      (kappa_tendsto_zero.pow 2).mul_const R
  filter_upwards [hp.eventually (Iio_mem_nhds Real.pi_pos),
    hr.eventually (Iio_mem_nhds Real.pi_pos)] with S hperiod hrad
  intro hS
  apply (sphereMap_injOn (p := p) (m := m) (a := -R) (b := R) hS hperiod).mono
  intro q hq
  have hrad' : S⁻¹*R < Real.pi := by simpa only [Compact.κ_square hS] using hrad
  refine ⟨(mul_lt_mul_of_pos_left hq.1 (inv_pos.mpr hS)).trans hrad',?_⟩
  exact ⟨(abs_lt.mp hq.2).1.le,(abs_lt.mp hq.2).2.le⟩

/-- A fixed open neighbourhood of each compact set has injective actual
pointed maps for all sufficiently large cap parameters. -/
 theorem sphereMap_eventually_injective_neighbourhood {p m : ℕ}
    {K : Set (Cartesian.Space p m)} (hK : IsCompact K) :
    ∃ U : Set (Cartesian.Space p m), IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ S : ℝ in atTop, ∀ hS : 0 < S, Set.InjOn (sphereMap p m S hS) U := by
  obtain ⟨R,hR,hKR⟩ := compact_subset_chartBox hK
  exact ⟨chartBox R,chartBox_isOpen p m R,hKR,sphereMap_eventually_injective_chartBox hR⟩

#print axioms compact_subset_chartBox
#print axioms sphereMap_eventually_injective_chartBox
#print axioms sphereMap_eventually_injective_neighbourhood

end
end RicciVerification.Pointed
