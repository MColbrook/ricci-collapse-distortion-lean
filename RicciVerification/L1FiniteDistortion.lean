module

public import RicciVerification.L1FiniteDistortionCore
public import RicciVerification.L1HfiveL1Endpoint
public import RicciVerification.FiniteStatement
public import RicciVerification.MetricUniqueness

/-! Actual arbitrary-measure L1 finite distortion for the paper's m=2 models.

Author: source_inventory Codex AI. The author is excluded from independent
body review and discloses prior source geometry/model/phase/region and shared
NY/CK strategy contributions. Reuse retains the actual finite-cut coarea,
arbitrary-measure L1 and source-localization endpoint; Root retains the actual
orbit metric, finite configuration and exact metric-uniqueness suppliers.
The auxiliary conditional core is instantiated HERE by that actual endpoint:
no NY, coarea, localization, distortion or target-convexity hypothesis remains.

One positive absolute constant is fixed before the measure space, measure,
p>=9, n>=2, every actual compatible source metric and every finite map with
an arbitrary positive common scale. No sigma-finiteness, finite measure,
nontrivial target, continuity or ambient extension estimate is assumed.
The public domains include the actual word-ball subtype and the paper's
literal finite coordinate configuration. Distances are the ACTUAL orbit
Riemannian distances, or explicitly the supplied IsPaperMetric distance.
The same geometry is fixed before the target is chosen.

The norm is genuinely L1, with its quotient/measure-space instances supplied
by Mathlib. The sharp lower power is (log n)^(1/4). The zero extension used
for a finite word-ball map is only a concrete global function; all analytic
increments used by the proof remain inside the finite domain. The known
m=1 L1 upper endpoint is unchanged. Quasi-isometry, snowflake and closed/GH
consequences are separate consumers.

Canonical Lp norm/measure, finite subtypes, choice, field and source metric
APIs retain their pinned Lean/Mathlib/TauCeti contributors and Apache 2.0
notices. No canonical implementation is copied or changed, and no global
instance or custom axiom is introduced. Focused checks, if authorized, use
this changed leaf and cached imports; no full audit/Comparator is claimed.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
open MeasureTheory
open scoped BigOperators ENNReal ContDiff Manifold
universe u
namespace RicciVerification.L1FiniteDistortion
noncomputable section
open Lattice HilbertVertical Cartesian Cartesian.Orbit
attribute [local instance] Classical.propDecidable

def obstructionConstant : ℝ :=
  L1FiniteDistortionCore.obstructionConstant L1HfiveL1Endpoint.l1EndpointConstant

theorem obstructionConstant_pos : 0<obstructionConstant :=
  L1FiniteDistortionCore.obstructionConstant_pos _

theorem actual_local_NY_bound {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) :
    L1FiniteDistortionCore.LocalNYBound (Lp ℝ 1 μ) L1HfiveL1Endpoint.l1EndpointConstant := by
  intro F R K hR hK
  simpa only [L1FiniteDistortionCore.localVerticalVector,L1HfiveL1Endpoint.localL1VerticalVector] using
    L1HfiveL1Endpoint.source_l1_local_endpoint F R K hR hK

theorem distortion_lower_on_indices {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    (F : Point 2→Lp ℝ 1 μ) {D a : ℝ} (ha : 0<a)
    (hmap : ∀h∈wordBall 2 n,∀k∈wordBall 2 n,
      a*orbitDistance p n h k≤‖F k-F h‖ ∧
        ‖F k-F h‖≤D*a*orbitDistance p n h k) :
    obstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4)≤D :=
  L1FiniteDistortionCore.distortion_lower_on_indices L1HfiveL1Endpoint.l1EndpointConstant_pos.le
    (actual_local_NY_bound μ) hp hn F ha hmap

def wordBallLift {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (f : {h : Point 2 // h∈wordBall 2 n}→Lp ℝ 1 μ) (h : Point 2) : Lp ℝ 1 μ :=
  if hh : h∈wordBall 2 n then f ⟨h,hh⟩ else 0

theorem wordBallLift_apply {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (f : {h : Point 2 // h∈wordBall 2 n}→Lp ℝ 1 μ)
    (h : Point 2) (hh : h∈wordBall 2 n) : wordBallLift f h=f ⟨h,hh⟩ := by
  simp only [wordBallLift,dif_pos hh]

/-- Every map on the finite word-ball subtype, with actual orbit distances. -/
theorem source_l1_word_ball_lower {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    (f : {h : Point 2 // h∈wordBall 2 n}→Lp ℝ 1 μ) {D a : ℝ} (ha : 0<a)
    (hmap : ∀x y : {h : Point 2 // h∈wordBall 2 n},
      a*orbitDistance p n x.val y.val≤‖f y-f x‖ ∧
        ‖f y-f x‖≤D*a*orbitDistance p n x.val y.val) :
    obstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4)≤D := by
  apply distortion_lower_on_indices μ hp hn (wordBallLift f) ha
  intro h hh k hk
  simpa only [wordBallLift_apply f h hh,wordBallLift_apply f k hk] using
    hmap ⟨h,hh⟩ ⟨k,hk⟩

/-- Literal finite configuration in the constructed actual Riemannian metric. -/
theorem source_l1_distortion_lower {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    (f : orbitConfiguration p 2 n→Lp ℝ 1 μ) {D a : ℝ} (ha : 0<a)
    (hmap : ∀x y : orbitConfiguration p 2 n,
      a * @dist (Space p 2) (cartesianMetricSpace p 2).toDist x.val y.val≤‖f y-f x‖ ∧
        ‖f y-f x‖≤D*a * @dist (Space p 2) (cartesianMetricSpace p 2).toDist x.val y.val) :
    obstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4)≤D :=
  L1FiniteDistortionCore.source_distortion_lower L1HfiveL1Endpoint.l1EndpointConstant_pos.le
    (actual_local_NY_bound μ) hp hn f ha hmap

/-- Any supplied exact paper metric, with the literal independent coordinate
configuration. Geometry is fixed before the target or its measure. -/
theorem source_finite_l1_lower {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p 2) (∞ : ℕ∞ω)
      (Cartesian.Space p 2) (fun z : Cartesian.Space p 2 => TangentSpace 𝓘(ℝ,Cartesian.Space p 2) z))
    (d : MetricSpace (Cartesian.Space p 2)) (hg : Cartesian.IsPaperMetric p 2 g d)
    (f : {z : Cartesian.Space p 2 | ∃h∈LatticeData.wordBall 2 n,
      z=LatticeData.dilatedPoint p n h}→Lp ℝ 1 μ) {D a : ℝ} (ha : 0<a)
    (hmap : ∀x y,a * @dist (Cartesian.Space p 2) d.toDist x.val y.val≤‖f y-f x‖ ∧
      ‖f y-f x‖≤D*a * @dist (Cartesian.Space p 2) d.toDist x.val y.val) :
    obstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4)≤D := by
  obtain ⟨_,hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  let toSource : orbitConfiguration p 2 n→
      {z : Cartesian.Space p 2 | ∃h∈LatticeData.wordBall 2 n,z=LatticeData.dilatedPoint p n h} :=
    fun x => ⟨x.val,by rw [LatticeData.configuration_eq_actual];exact x.property⟩
  exact source_l1_distortion_lower μ hp hn (fun x => f (toSource x)) ha
    (fun x y => hmap (toSource x) (toSource y))

/-- One absolute positive constant before every source realization and every
arbitrary-measure L1 target, with no residual analytic hypothesis. -/
theorem exists_source_finite_l1_lower :
    ∃c : ℝ,0<c ∧ ∀(p n : ℕ),9≤p → 2≤n →
      ∀(g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p 2) (∞ : ℕ∞ω)
        (Cartesian.Space p 2) (fun z : Cartesian.Space p 2 => TangentSpace 𝓘(ℝ,Cartesian.Space p 2) z))
        (d : MetricSpace (Cartesian.Space p 2)),Cartesian.IsPaperMetric p 2 g d →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
        (f : {z : Cartesian.Space p 2 | ∃h∈LatticeData.wordBall 2 n,
          z=LatticeData.dilatedPoint p n h}→Lp ℝ 1 μ) (D a : ℝ),0<a →
        (∀x y,a * @dist (Cartesian.Space p 2) d.toDist x.val y.val≤‖f y-f x‖ ∧
          ‖f y-f x‖≤D*a * @dist (Cartesian.Space p 2) d.toDist x.val y.val) →
        c*Real.log (n : ℝ)^((1 : ℝ)/4)≤D := by
  refine ⟨obstructionConstant,obstructionConstant_pos,?_⟩
  intro p n hp hn g d hg Ω _inst μ f D a ha hmap
  exact source_finite_l1_lower μ hp hn g d hg f ha hmap

end
end RicciVerification.L1FiniteDistortion
end

#print axioms RicciVerification.L1FiniteDistortion.obstructionConstant
#print axioms RicciVerification.L1FiniteDistortion.obstructionConstant_pos
#print axioms RicciVerification.L1FiniteDistortion.actual_local_NY_bound
#print axioms RicciVerification.L1FiniteDistortion.distortion_lower_on_indices
#print axioms RicciVerification.L1FiniteDistortion.wordBallLift
#print axioms RicciVerification.L1FiniteDistortion.wordBallLift_apply
#print axioms RicciVerification.L1FiniteDistortion.source_l1_word_ball_lower
#print axioms RicciVerification.L1FiniteDistortion.source_l1_distortion_lower
#print axioms RicciVerification.L1FiniteDistortion.source_finite_l1_lower
#print axioms RicciVerification.L1FiniteDistortion.exists_source_finite_l1_lower
