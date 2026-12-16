module

public import RicciVerification.L1FiniteDistortion
public import RicciVerification.HilbertNonembedding
public import RicciVerification.SnowflakeGeometry
public import RicciVerification.SnowflakeScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual arbitrary-measure L1 nonembedding and sharp snowflake obstruction.

Author: source_inventory Codex AI, excluded from independent review of these
new bodies. Prior source/NY/CK/model/phase/region strategy and authored
suppliers are disclosed. The actual arbitrary-measure finite L1 lower bound
is imported unconditionally. No NY, distortion, separation, metric-identification
or snowflake lower bound is an extra premise.

The no-QI proof reuses Root's actual finite configuration separation
sqrt(n)/30000 and the proved abstract separation/distortion obstruction.
The snowflake proof adapts Root's Hilbert proof's purely metric finite-aspect
argument and checked optimized index, using the ACTUAL L1 finite obstruction
instead of a Hilbert theorem. All target spaces are real Lp at exponent one
over arbitrary measures, with no sigma-finiteness or finite-measure premise.

Every domain distance is explicitly the constructed Riemannian distance,
or the supplied compatible IsPaperMetric distance. The same g,d are fixed
before target choice; their proved uniqueness performs the transport.
A common positive scale and arbitrary coarse additive constants are retained.
The snowflake domain is exactly 1/2<=alpha<1, with absolute loss
(1-alpha)^(-1/4). Closed/GH/volume transfers are intentionally separate.

Canonical filters, logarithmic/power divergence, norm-distance identities,
real powers and ordered fields retain their pinned Lean/Mathlib original
contributors and Apache 2.0 notices. Reuse retains the actual coarea/L1
endpoint and all prior authors retain their recorded source proofs.
No canonical code or accepted source is modified, no global instance or
custom axiom is introduced. This leaf alone is not a full-paper certificate.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option Elab.async false
open MeasureTheory Filter
open scoped BigOperators ENNReal ContDiff Manifold
universe u
namespace RicciVerification.L1NonembeddingSnowflake
noncomputable section
open Lattice HilbertVertical Cartesian Cartesian.Orbit

theorem no_quasi_isometric_l1 {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (hp : 9≤p) :
    ¬∃(f : Space p 2→Lp ℝ 1 μ)(A B : ℝ),1≤A ∧ 0≤B ∧
      ∀x y,@dist (Space p 2) (cartesianMetricSpace p 2).toDist x y/A-B≤‖f y-f x‖ ∧
        ‖f y-f x‖≤A * @dist (Space p 2) (cartesianMetricSpace p 2).toDist x y+B := by
  let E : ℕ→Set (Space p 2) := fun n => orbitConfiguration p 2 (n+2)
  let lower : ℕ→ℝ := fun n =>
    L1FiniteDistortion.obstructionConstant*Real.log ((n+2 : ℕ) : ℝ)^((1 : ℝ)/4)
  have hnat : Tendsto (fun n : ℕ => ((n+2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hsepLimit : Tendsto (fun n : ℕ => Real.sqrt ((n+2 : ℕ) : ℝ)/30000) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) (Real.tendsto_sqrt_atTop.comp hnat)
  have hdiv : Tendsto lower atTop atTop :=
    Tendsto.const_mul_atTop L1FiniteDistortion.obstructionConstant_pos
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/4)).comp
        (Real.tendsto_log_atTop.comp hnat))
  have hsep : ∀R : ℝ,∀ᶠ n in atTop,∀x∈E n,∀y∈E n,x≠y →
      R≤@dist (Space p 2) (cartesianMetricSpace p 2).toDist x y := by
    intro R
    filter_upwards [hsepLimit.eventually (eventually_ge_atTop R)] with n hn
    intro x hx y hy hxy
    exact hn.trans (orbitConfiguration_separated hp (Or.inr rfl)
      (by omega : 2≤n+2) hx hy hxy)
  have hnorm (v w : Lp ℝ 1 μ) : dist v w=‖w-v‖ := by
    rw [dist_eq_norm,norm_sub_rev]
  have hlower : ∀n (f : Space p 2→Lp ℝ 1 μ)(D : ℝ),
      @HasDistortionAtMostOn (Space p 2) (Lp ℝ 1 μ) (cartesianMetricSpace p 2)
        inferInstance f (E n) D → lower n≤D := by
    intro n f D hdist
    obtain ⟨a,ha,hbd⟩ := hdist
    apply L1FiniteDistortion.distortion_lower_on_indices μ hp (by omega : 2≤n+2)
      (fun h => f (point (dilated (n+2) h))) ha
    intro h hh k hk
    have he := hbd (point (dilated (n+2) h)) (show point (dilated (n+2) h)∈E n from ⟨h,hh,rfl⟩)
      (point (dilated (n+2) k)) (show point (dilated (n+2) k)∈E n from ⟨k,hk,rfl⟩)
    simpa only [orbitDistance,hnorm] using he
  have hcriterion := @separation_distortion_obstruction (Space p 2) (Lp ℝ 1 μ)
    (cartesianMetricSpace p 2) inferInstance E lower hsep hdiv hlower
  rintro ⟨f,A,B,hA,hB,hqi⟩
  apply hcriterion
  refine ⟨f,A,B,hA,hB,?_⟩
  intro x y
  simpa only [hnorm] using hqi x y

theorem source_no_quasi_isometric_l1 {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (hp : 9≤p)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p 2) (∞ : ℕ∞ω)
      (Cartesian.Space p 2) (fun z : Cartesian.Space p 2 => TangentSpace 𝓘(ℝ,Cartesian.Space p 2) z))
    (d : MetricSpace (Cartesian.Space p 2)) (hg : Cartesian.IsPaperMetric p 2 g d) :
    ¬∃(f : Cartesian.Space p 2→Lp ℝ 1 μ)(A B : ℝ),1≤A ∧ 0≤B ∧
      ∀x y,@dist (Cartesian.Space p 2) d.toDist x y/A-B≤‖f y-f x‖ ∧
        ‖f y-f x‖≤A * @dist (Cartesian.Space p 2) d.toDist x y+B := by
  obtain ⟨_,hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  exact no_quasi_isometric_l1 μ hp

theorem snowflake_lower_on_indices {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    {delta D a : ℝ} (hdelta : 0≤delta) (ha : 0<a) (hD : 0≤D)
    (F : Point 2→Lp ℝ 1 μ)
    (hmap : ∀h∈wordBall 2 n,∀k∈wordBall 2 n,
      a*(orbitDistance p n h k)^(1-delta)≤‖F k-F h‖ ∧
        ‖F k-F h‖≤D*a*(orbitDistance p n h k)^(1-delta)) :
    L1FiniteDistortion.obstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4)≤
      D*(5760000*(n : ℝ)^2)^delta := by
  have hn0 : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hU : 0<192*(n : ℝ)^2 := by positivity
  apply L1FiniteDistortion.distortion_lower_on_indices μ hp hn F
    (div_pos ha (Real.rpow_pos_of_pos hU delta))
  intro h hh k hk
  by_cases he : h=k
  · subst k
    have hd0 : orbitDistance p n h h=0 :=
      @dist_self (Space p 2) (cartesianMetricSpace p 2).toPseudoMetricSpace _
    rw [hd0]
    simp only [sub_self,norm_zero,mul_zero,le_refl,and_self]
  · have hb := Snowflake.pair_transfer (by norm_num : (0 : ℝ)<1/30000)
      (orbitDistance_ge_fixed hp (Or.inr rfl) hn hh hk he)
      (orbitDistance_le_polynomial hp (Or.inr rfl) hn hh hk) hdelta ha hD (hmap h hh k hk)
    have heq : (192*(n : ℝ)^2)/((1 : ℝ)/30000)=5760000*(n : ℝ)^2 := by ring
    simpa only [heq] using hb

def snowflakeConstant : ℝ :=
  L1FiniteDistortion.obstructionConstant/Snowflake.aspectLoss

theorem snowflakeConstant_pos : 0<snowflakeConstant :=
  div_pos L1FiniteDistortion.obstructionConstant_pos Snowflake.aspectLoss_pos

theorem whole_l1_snowflake_distortion_lower {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (hp : 9≤p) {alpha D a : ℝ}
    (halpha : 1/2≤alpha) (halpha1 : alpha<1) (ha : 0<a) (hD : 0≤D)
    (F : Space p 2→Lp ℝ 1 μ)
    (hmap : ∀x y,a*(@dist (Space p 2) (cartesianMetricSpace p 2).toDist x y)^alpha≤‖F y-F x‖ ∧
      ‖F y-F x‖≤D*a*(@dist (Space p 2) (cartesianMetricSpace p 2).toDist x y)^alpha) :
    snowflakeConstant*(1-alpha)^(-(1 : ℝ)/4)≤D := by
  let delta : ℝ := 1-alpha
  have hd : 0<delta := by dsimp only [delta];linarith only [halpha1]
  have hd1 : delta≤1 := by dsimp only [delta];linarith only [halpha]
  obtain ⟨n,hn,hlog,haspect⟩ := Snowflake.exists_optimized_index hd hd1
  have healpha : 1-delta=alpha := by dsimp only [delta];ring
  have hb := snowflake_lower_on_indices μ hp hn hd.le ha hD
    (fun h => F (point (dilated n h))) (by
      intro h hh k hk
      simpa only [orbitDistance,healpha] using hmap (point (dilated n h)) (point (dilated n k)))
  have hpow := Real.rpow_le_rpow (by positivity : 0≤1/delta) hlog
    (by norm_num : (0 : ℝ)≤1/4)
  have hlo := mul_le_mul_of_nonneg_left hpow L1FiniteDistortion.obstructionConstant_pos.le
  have hhi := mul_le_mul_of_nonneg_left haspect hD
  have hfull := (hlo.trans hb).trans hhi
  have hepow : (1/delta)^((1 : ℝ)/4)=delta^(-(1 : ℝ)/4) := by
    rw [one_div,Real.inv_rpow hd.le,show (-(1 : ℝ)/4)=-((1 : ℝ)/4) by ring,Real.rpow_neg hd.le]
  rw [hepow] at hfull
  change (L1FiniteDistortion.obstructionConstant/Snowflake.aspectLoss)*delta^(-(1 : ℝ)/4)≤D
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ Snowflake.aspectLoss_pos).mpr hfull

theorem source_l1_snowflake_lower {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (hp : 9≤p)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p 2) (∞ : ℕ∞ω)
      (Cartesian.Space p 2) (fun z : Cartesian.Space p 2 => TangentSpace 𝓘(ℝ,Cartesian.Space p 2) z))
    (d : MetricSpace (Cartesian.Space p 2)) (hg : Cartesian.IsPaperMetric p 2 g d)
    {alpha D a : ℝ} (halpha : 1/2≤alpha) (halpha1 : alpha<1) (ha : 0<a) (hD : 0≤D)
    (F : Cartesian.Space p 2→Lp ℝ 1 μ)
    (hmap : ∀x y,a*(@dist (Cartesian.Space p 2) d.toDist x y)^alpha≤‖F y-F x‖ ∧
      ‖F y-F x‖≤D*a*(@dist (Cartesian.Space p 2) d.toDist x y)^alpha) :
    snowflakeConstant*(1-alpha)^(-(1 : ℝ)/4)≤D := by
  obtain ⟨_,hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  exact whole_l1_snowflake_distortion_lower μ hp halpha halpha1 ha hD F hmap

theorem exists_source_l1_snowflake_lower :
    ∃c : ℝ,0<c ∧ ∀p : ℕ,9≤p →
      ∀(g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,Cartesian.Space p 2) (∞ : ℕ∞ω)
        (Cartesian.Space p 2) (fun z : Cartesian.Space p 2 => TangentSpace 𝓘(ℝ,Cartesian.Space p 2) z))
        (d : MetricSpace (Cartesian.Space p 2)),Cartesian.IsPaperMetric p 2 g d →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (alpha D a : ℝ)
        (F : Cartesian.Space p 2→Lp ℝ 1 μ),
        1/2≤alpha → alpha<1 → 0<a → 0≤D →
        (∀x y,a*(@dist (Cartesian.Space p 2) d.toDist x y)^alpha≤‖F y-F x‖ ∧
          ‖F y-F x‖≤D*a*(@dist (Cartesian.Space p 2) d.toDist x y)^alpha) →
        c*(1-alpha)^(-(1 : ℝ)/4)≤D := by
  refine ⟨snowflakeConstant,snowflakeConstant_pos,?_⟩
  intro p hp g d hg Ω _inst μ alpha D a F halpha halpha1 ha hD hmap
  exact source_l1_snowflake_lower μ hp g d hg halpha halpha1 ha hD F hmap

end
end RicciVerification.L1NonembeddingSnowflake
end

#print axioms RicciVerification.L1NonembeddingSnowflake.no_quasi_isometric_l1
#print axioms RicciVerification.L1NonembeddingSnowflake.source_no_quasi_isometric_l1
#print axioms RicciVerification.L1NonembeddingSnowflake.snowflake_lower_on_indices
#print axioms RicciVerification.L1NonembeddingSnowflake.snowflakeConstant
#print axioms RicciVerification.L1NonembeddingSnowflake.snowflakeConstant_pos
#print axioms RicciVerification.L1NonembeddingSnowflake.whole_l1_snowflake_distortion_lower
#print axioms RicciVerification.L1NonembeddingSnowflake.source_l1_snowflake_lower
#print axioms RicciVerification.L1NonembeddingSnowflake.exists_source_l1_snowflake_lower
