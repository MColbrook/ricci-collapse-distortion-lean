module

public import RicciVerification.L1SourceDilations
public import RicciVerification.L1GroupProfile
public import RicciVerification.L1UnitCylinder
public import RicciVerification.LatticeStatement

/-! Genuine scalar L1 embeddings of the actual m=1 integer word balls
with the full source H+epsilon_n sqrt(|z|) profile. The actual source
bumpy graphs, fixed finite dilation net, explicit rescaling and actual
horizontal coordinates discharge every construction estimate. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory
open scoped NNReal ContDiff
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev EndpointTarget (J : ℕ) :=
  (Fin 3 × (Fin (J+1) × State)) →₁[
    (Measure.count : Measure (Fin 3)).prod (dilationStateMeasure (J+1))] ℝ

lemma horizontalSize_one (g : HeisenbergPoint 1) :
    Lattice.horizontalSize g = groupHorizontalMagnitude g := by
  simp [Lattice.horizontalSize,Lattice.euclideanSize,Fin.sum_univ_one,
    Real.sqrt_sq_eq_abs,groupHorizontalMagnitude]

lemma realify_relative_horizontal (h k : Lattice.Point 1) :
    groupHorizontalMagnitude (Lattice.realify (h⁻¹*k)) =
      |(k.x 0 : ℝ)-(h.x 0 : ℝ)|+|(k.y 0 : ℝ)-(h.y 0 : ℝ)| := by
  simp only [groupHorizontalMagnitude,Lattice.realify,Lattice.mul_x,Lattice.inv_x,
    Lattice.mul_y,Lattice.inv_y,Int.cast_add,Int.cast_neg]
  congr 1 <;> congr 1 <;> ring

lemma realify_word_difference_central_range {n : ℕ} {h k : Lattice.Point 1}
    (hh : h ∈ Lattice.wordBall 1 n) (hk : k ∈ Lattice.wordBall 1 n) :
    (Lattice.realify (h⁻¹*k)).z = 0 ∨
      (1 ≤ |(Lattice.realify (h⁻¹*k)).z| ∧ |(Lattice.realify (h⁻¹*k)).z| ≤ 4*(n : ℝ)^2) := by
  have hb := (Lattice.wordBall_coordinate_bounds (Lattice.wordBall_difference hh hk)).2.2
  have hzN : |((h⁻¹*k).z : ℝ)| ≤ 4*(n : ℝ)^2 := by
    have hb' : |(h⁻¹*k).z| ≤ 4*(n : ℤ)^2 := by
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hb
      nlinarith only [hb]
    exact_mod_cast hb'
  by_cases hz : (h⁻¹*k).z = 0
  · left
    simpa only [Lattice.realify,hz,Int.cast_zero]
  · right
    refine ⟨?_,hzN⟩
    change (1 : ℝ) ≤ |((h⁻¹*k).z : ℝ)|
    exact_mod_cast Int.one_le_abs hz

/-- Genuine full source profile on all pairs in the actual word ball.
J and K are absolute, preceding n; the target is one actual scalar L1
space. Every geometric/analytic source estimate is already proved. -/
theorem source_m1_l1_wordball_profile : ∃ J : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 2 ≤ n → ∃ G : Lattice.Point 1 → EndpointTarget J,
      ∀ h k : Lattice.Point 1, h ∈ Lattice.wordBall 1 n → k ∈ Lattice.wordBall 1 n →
        (Lattice.horizontalSize (Lattice.realify (h⁻¹*k))+
          Lattice.sourceEpsilon n*Real.sqrt |((h⁻¹*k).z : ℝ)|)/(142*(1152*K+1153)) ≤ ‖G k-G h‖ ∧
        ‖G k-G h‖ ≤ (K+1)*(Lattice.horizontalSize (Lattice.realify (h⁻¹*k))+
          Lattice.sourceEpsilon n*Real.sqrt |((h⁻¹*k).z : ℝ)|) := by
  obtain ⟨ρ,hρ2,J,K,hK,hfamily⟩ := source_absolute_dilation_family
  refine ⟨J,K,hK,?_⟩
  intro n hn
  obtain ⟨F,hrel,hmul,hinv,hX,hY,hZ,habs,hcentral⟩ := hfamily (endpointAlpha n) (endpointAlpha_ge_two n)
  let G0 : Lattice.Point 1 → (Fin (J+1) × State) →₁[dilationStateMeasure (J+1)] ℝ :=
    fun h => rescaledGroupMap (endpointScale n) F (Lattice.realify h)
  obtain ⟨G,hG⟩ := adjoin_dilation_horizontal J
    (fun h : Lattice.Point 1 => (h.x 0 : ℝ)) (fun h : Lattice.Point 1 => (h.y 0 : ℝ)) G0
  refine ⟨G,?_⟩
  intro h k hh hk
  have hσ := endpointScale_pos hn
  have hpair := rescaledGroupMap_relative hσ F hrel (Lattice.realify h) (Lattice.realify k)
  rw [←Lattice.realify_inv,←Lattice.realify_mul] at hpair
  have hnorm : ‖G k-G h‖ = Lattice.horizontalSize (Lattice.realify (h⁻¹*k))+
      ‖rescaledGroupMap (endpointScale n) F (Lattice.realify (h⁻¹*k))‖ := by
    rw [hG]
    change |(k.x 0 : ℝ)-(h.x 0 : ℝ)|+|(k.y 0 : ℝ)-(h.y 0 : ℝ)|+
      ‖rescaledGroupMap (endpointScale n) F (Lattice.realify k)-
        rescaledGroupMap (endpointScale n) F (Lattice.realify h)‖ = _
    rw [hpair,horizontalSize_one,realify_relative_horizontal]
  have hb := rescaledGroupMap_finite_profile hn hρ2 F hK.le hmul hinv hX hY hZ habs hcentral
    (Lattice.realify (h⁻¹*k)) (realify_word_difference_central_range hh hk)
  rw [←horizontalSize_one,←hnorm] at hb
  exact hb

#print axioms horizontalSize_one
#print axioms realify_word_difference_central_range
#print axioms source_m1_l1_wordball_profile

end
end RicciVerification.L1Endpoint
