module

public import RicciVerification.L1WordBallEmbedding
public import RicciVerification.MetricUniqueness

/-! The exceptional m=1,L1 finite-profile upper endpoint in the exact
source ambient Riemannian metric. The domain is the literal independently
presented source configuration. All estimates come from the constructed
source cut family and the proved actual lattice metric comparison; no
literature endpoint theorem, graph bound or metric surrogate is assumed. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open MeasureTheory Bundle Manifold
open scoped NNReal ContDiff Manifold Bundle
namespace RicciVerification.L1Endpoint
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Actual uniform L1 upper distortion for every m=1 source finite
configuration, with one absolute scalar L1 target and constant before p,n. -/
theorem source_m1_l1_upper_actual : ∃ J : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (p n : ℕ), 9 ≤ p → 2 ≤ n →
      ∃ (f : {q : Cartesian.Space p 1 | ∃ h ∈ LatticeData.wordBall 1 n,
          q = LatticeData.dilatedPoint p n h} → EndpointTarget J) (a : ℝ), 0 < a ∧
        ∀ x y, a * @dist (Cartesian.Space p 1) (Cartesian.cartesianMetricSpace p 1).toDist x.val y.val ≤ ‖f y-f x‖ ∧
          ‖f y-f x‖ ≤ C*a* @dist (Cartesian.Space p 1) (Cartesian.cartesianMetricSpace p 1).toDist x.val y.val := by
  obtain ⟨J,K,hK,hword⟩ := source_m1_l1_wordball_profile
  let D : ℝ := 142*(1152*K+1153)
  let U : ℝ := K+1
  let C : ℝ := 240000*D*U
  have hD : 0 < D := by dsimp [D];positivity
  have hU : 0 < U := by dsimp [U];linarith
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨J,C,hC,?_⟩
  intro p n hp hn
  obtain ⟨G,hG⟩ := hword n hn
  let X := {q : Cartesian.Space p 1 | ∃ h ∈ LatticeData.wordBall 1 n,
    q = LatticeData.dilatedPoint p n h}
  let idx (q : X) : Lattice.Point 1 := LatticeData.toLattice (Classical.choose q.property)
  have hidxmem (q : X) : idx q ∈ Lattice.wordBall 1 n :=
    LatticeData.toLattice_mem_wordBall (Classical.choose_spec q.property).1
  have hidxpoint (q : X) : q.val = Cartesian.Orbit.point (Lattice.dilated n (idx q)) := by
    have hh := (Classical.choose_spec q.property).2
    simpa only [LatticeData.dilatedPoint_eq,idx] using hh
  have hA := Lattice.sourceA_pos hn
  refine ⟨fun q => G (idx q),1/(8*Lattice.sourceA n*D),by positivity,?_⟩
  intro x y
  have hb := hG (idx x) (idx y) (hidxmem x) (hidxmem y)
  have hg := Lattice.source_lemma_3_2_pair hp (Or.inl rfl) hn (hidxmem x) (hidxmem y)
  rw [←hidxpoint x,←hidxpoint y] at hg
  let P := Lattice.horizontalSize (Lattice.realify ((idx x)⁻¹*idx y))+
    Lattice.sourceEpsilon n*Real.sqrt |(((idx x)⁻¹*idx y).z : ℝ)|
  let d := @dist (Cartesian.Space p 1) (Cartesian.cartesianMetricSpace p 1).toDist x.val y.val
  change P/D ≤ ‖G (idx y)-G (idx x)‖ ∧ ‖G (idx y)-G (idx x)‖ ≤ U*P at hb
  change P/30000 ≤ d/Lattice.sourceA n ∧ d/Lattice.sourceA n ≤ 8*P at hg
  constructor
  · calc
      _ = (d/Lattice.sourceA n)/(8*D) := by field_simp [hA.ne',hD.ne'] <;> ring
      _ ≤ (8*P)/(8*D) := (div_le_div_iff_of_pos_right (by positivity : 0 < 8*D)).2 hg.2
      _ = P/D := by field_simp [hD.ne'] <;> ring
      _ ≤ _ := hb.1
  · have hP : P ≤ 30000*(d/Lattice.sourceA n) := by
      have hh := (div_le_iff₀ (by norm_num : (0 : ℝ) < 30000)).1 hg.1
      nlinarith only [hh]
    calc
      _ ≤ U*P := hb.2
      _ ≤ U*(30000*(d/Lattice.sourceA n)) := mul_le_mul_of_nonneg_left hP hU.le
      _ = _ := by dsimp [C];field_simp [hA.ne',hD.ne'] <;> ring

/-- The same exceptional source endpoint for every smooth metric and
metric distance satisfying the literal exact paper tensor/path-distance
condition. Distances are explicitly supplied, with no Euclidean instance. -/
theorem source_m1_l1_upper : ∃ J : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (p n : ℕ), 9 ≤ p → 2 ≤ n →
      ∀ (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p 1) (∞ : ℕ∞ω)
          (Cartesian.Space p 1) (fun q : Cartesian.Space p 1 => TangentSpace 𝓘(ℝ,Cartesian.Space p 1) q))
        (d : MetricSpace (Cartesian.Space p 1)), Cartesian.IsPaperMetric p 1 g d →
        ∃ (f : {q : Cartesian.Space p 1 | ∃ h ∈ LatticeData.wordBall 1 n,
            q = LatticeData.dilatedPoint p n h} → EndpointTarget J) (a : ℝ), 0 < a ∧
          ∀ x y, a * @dist (Cartesian.Space p 1) d.toDist x.val y.val ≤ ‖f y-f x‖ ∧
            ‖f y-f x‖ ≤ C*a* @dist (Cartesian.Space p 1) d.toDist x.val y.val := by
  obtain ⟨J,C,hC,hall⟩ := source_m1_l1_upper_actual
  refine ⟨J,C,hC,?_⟩
  intro p n hp hn g d hg
  obtain ⟨_,hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  exact hall p n hp hn

#print axioms source_m1_l1_upper_actual
#print axioms source_m1_l1_upper

end
end RicciVerification.L1Endpoint
