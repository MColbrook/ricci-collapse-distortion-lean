module

public import RicciVerification.MainSubmissionData
public import RicciVerification.EuclideanBlowdownLimits
public import RicciVerification.SourceCommonAmbientRegimes
public import RicciVerification.FiniteStatement
public import RicciVerification.LsSubmissionStatement
public import RicciVerification.L1FiniteEndpoint
public import RicciVerification.L1FiniteDistortion
public import RicciVerification.L1NonembeddingSnowflake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Full source Theorems1.1/1.3 and Proposition7.1 on the actual SAME examples.

Author: mathematical_review Codex AI. This implements a separately credited
AI draft, with primary elaboration fixes as recorded. The author wrote
upstream NY/CK/corona/compactness/sampling suppliers and participated in their
shared strategy; these roles are excluded from independent body reviews.
Source's actual arbitrary-measure L1 finite/no-QI proof, Reuse's actual
scalar/Bochner/localization theorem, Root's profile assembly and the existing
Hilbert, Banach/Ls, geometric and limit constructions retain their original
attribution. Canonical equivalence, finite-cardinality, power, measure/Lp,
metric and filter APIs retain pinned Lean/Mathlib/Tau Ceti authorship.

The constants and the actual metric witnesses precede all targets. The same
literal finite configurations are pulled through the SAME Euclidean/source
diffeomorphism for cardinality, separation, Hilbert lower/upper and L1 lower/
upper. Dimension choices are exactly p=d-4 for m=1 and p=d-6 for m=2.

Every proper moving-basepoint common-ambient limit receives the proved
absolute Euclidean embedding. The fixed-point target is constructed and
the WHOLE original sequence converges from EVERY fixed point. No arbitrary
limit identification, existence, NY inequality or metric comparison is a
premise of any final source result. No equivalence with an external GHSpace
notion is asserted. This file imports no Solution or Challenge, avoiding
public assembly cycles; it changes no accepted supplier.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
set_option Elab.async false
open Bundle Manifold Filter MeasureTheory
open scoped BigOperators ContDiff Manifold ENNReal Topology
universe u v w
namespace RicciVerification.MainSubmission
noncomputable section
attribute [local instance] Classical.propDecidable

theorem source_configuration_eq_actual (p m n : ℕ) :
    SourceConfiguration p m n=HilbertVertical.orbitConfiguration p m n :=
  LatticeData.configuration_eq_actual p m n

theorem scalar_upper_mono {X : Type*} {dx : X → X → ℝ} {E : Set X}
    {s : ℝ≥0∞} {D D' : ℝ} (hdx : ∀x y,0≤dx x y)
    (hDD : D≤D') (h : ScalarUpper dx E s D) : ScalarUpper dx E s D' := by
  obtain ⟨Ω,mΩ,hΩ⟩ := h
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨μ,f,a,ha,hf⟩ := hΩ
  refine ⟨Ω,mΩ,μ,f,a,ha,?_⟩
  intro x y
  refine ⟨(hf x y).1,(hf x y).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD ha.le) (hdx _ _)

theorem scalar_upper_transport {X Y : Type*} {dx : X → X → ℝ} {dy : Y → Y → ℝ}
    {E : Set X} {F : Set Y} (e : E≃F)
    (he : ∀x y,dy (e x).val (e y).val=dx x.val y.val)
    {s : ℝ≥0∞} {D : ℝ} (h : ScalarUpper dy F s D) : ScalarUpper dx E s D := by
  obtain ⟨Ω,mΩ,hΩ⟩ := h
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨μ,f,a,ha,hf⟩ := hΩ
  refine ⟨Ω,mΩ,μ,(fun x => f (e x)),a,ha,?_⟩
  intro x y
  simpa only [he] using hf (e x) (e y)

theorem scalar_lower_transport {X Y : Type*} {dx : X → X → ℝ} {dy : Y → Y → ℝ}
    {E : Set X} {F : Set Y} (e : E≃F)
    (he : ∀x y,dy (e x).val (e y).val=dx x.val y.val)
    {s : ℝ≥0∞} {b : ℝ} (h : ScalarLower.{u} dy F s b) : ScalarLower.{u} dx E s b := by
  intro Ω _inst μ f D a ha hf
  apply h Ω μ (fun y => f (e.symm y)) D a ha
  intro x y
  have hxy := he (e.symm x) (e.symm y)
  simp only [e.apply_symm_apply] at hxy
  simpa only [hxy] using hf (e.symm x) (e.symm y)

theorem hilbert_lower_transport {X Y : Type*} {dx : X → X → ℝ} {dy : Y → Y → ℝ}
    {E : Set X} {F : Set Y} (e : E≃F)
    (he : ∀x y,dy (e x).val (e y).val=dx x.val y.val)
    {b : ℝ} (h : HilbertLower.{u,v} dy F b) : HilbertLower.{u,v} dx E b := by
  intro 𝕜 H _instK _instN _instH f D a ha hf
  apply h 𝕜 H (fun y => f (e.symm y)) D a ha
  intro x y
  have hxy := he (e.symm x) (e.symm y)
  simp only [e.apply_symm_apply] at hxy
  simpa only [hxy] using hf (e.symm x) (e.symm y)

theorem hilbert_lower_mono {X : Type*} {dx : X → X → ℝ} {E : Set X}
    {b b' : ℝ} (hbb : b'≤b) (h : HilbertLower.{u,v} dx E b) : HilbertLower.{u,v} dx E b' := by
  intro 𝕜 H _instK _instN _instH f D a ha hf
  exact hbb.trans (h 𝕜 H f D a ha hf)

theorem scalar_lower_mono {X : Type*} {dx : X → X → ℝ} {E : Set X}
    {s : ℝ≥0∞} {b b' : ℝ} (hbb : b'≤b) (h : ScalarLower.{u} dx E s b) :
    ScalarLower.{u} dx E s b' := by
  intro Ω _inst μ f D a ha hf
  exact hbb.trans (h Ω μ f D a ha hf)

theorem source_scalar_upper {s : ℝ≥0∞} (hs : 1≤s) (hsTop : s≠(∞ : ℝ≥0∞))
    {p m n : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) (hn : 2≤n)
    (g : SourceSmoothMetric p m) (dX : MetricSpace (Cartesian.Space p m))
    (hg : Cartesian.IsPaperMetric p m g dX) :
    ScalarUpper (@dist _ dX.toDist) (SourceConfiguration p m n) s
      (HilbertUpper.sharpLsUpperConstant*Real.log (n : ℝ)^(ProfileExponent s)) := by
  obtain ⟨N,f,a,ha,hf⟩ := LatticeData.source_finite_ls_upper hs hsTop hp hm hn g dX hg
  exact ⟨Fin N × ℝ,inferInstance,
    (Measure.count : Measure (Fin N)).prod (ProbabilityTheory.gaussianReal 0 1),f,a,ha,hf⟩

theorem source_hilbert_lower {p m n : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) (hn : 2≤n) :
    HilbertLower.{u,v} (@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist)
      (SourceConfiguration p m n)
      (HilbertVertical.hilbertObstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4)) := by
  intro 𝕜 H _instK _instN _instH f D a ha hf
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  let e : HilbertVertical.orbitConfiguration p m n → SourceConfiguration p m n :=
    fun x => ⟨x.val,by rw [source_configuration_eq_actual];exact x.property⟩
  exact HilbertVertical.source_hilbert_distortion_lower hp hm hn (fun x => f (e x)) ha
    (fun x y => hf (e x) (e y))

theorem source_m1_l1_lower {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    (g : SourceSmoothMetric p 1) (dX : MetricSpace (Cartesian.Space p 1))
    (hg : Cartesian.IsPaperMetric p 1 g dX) :
    ScalarLower.{u} (@dist _ dX.toDist) (SourceConfiguration p 1 n) 1 1 := by
  letI : Fact (1≤(1 : ℝ≥0∞)) := ⟨le_rfl⟩
  intro Ω _inst μ f D a ha hf
  exact BanachSubmission.source_finite_distortion_ge_one hp (Or.inl rfl) hn g dX hg f ha hf

theorem source_m2_l1_lower {p n : ℕ} (hp : 9≤p) (hn : 2≤n)
    (g : SourceSmoothMetric p 2) (dX : MetricSpace (Cartesian.Space p 2))
    (hg : Cartesian.IsPaperMetric p 2 g dX) :
    ScalarLower.{u} (@dist _ dX.toDist) (SourceConfiguration p 2 n) 1
      (L1FiniteDistortion.obstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4)) := by
  intro Ω _inst μ f D a ha hf
  exact L1FiniteDistortion.source_finite_l1_lower μ hp hn g dX hg f ha hf

theorem exists_source_m1_l1_upper :
    ∃C : ℝ,0<C ∧ ∀(p n : ℕ),9≤p → 2≤n →
      ∀(g : SourceSmoothMetric p 1)(dX : MetricSpace (Cartesian.Space p 1)),
        Cartesian.IsPaperMetric p 1 g dX →
          ScalarUpper (@dist _ dX.toDist) (SourceConfiguration p 1 n) 1 C := by
  obtain ⟨J,C,hC,hall⟩ := L1Endpoint.source_m1_l1_upper
  refine ⟨C,hC,?_⟩
  intro p n hp hn g dX hg
  obtain ⟨f,a,ha,hf⟩ := hall p n hp hn g dX hg
  exact ⟨Fin 3 × (Fin (J+1) × L1Endpoint.State),inferInstance,
    (Measure.count : Measure (Fin 3)).prod (L1Endpoint.dilationStateMeasure (J+1)),f,a,ha,hf⟩

/-- Full sharp finite profiles, including BOTH literal L1 endpoints and
arbitrary-measure lower bounds; no analytic endpoint is a hypothesis. -/
theorem source_proposition_7_1 : FullFiniteProfileResult.{u} := by
  refine ⟨?_,?_,?_⟩
  · intro s hs hsTop
    obtain ⟨c,hc,hLower⟩ := LsSubmission.finite_ls_lower s hs hsTop
    refine ⟨c,HilbertUpper.sharpLsUpperConstant,hc,HilbertUpper.sharpLsUpperConstant_pos,?_⟩
    intro p m n hp hm hn g dX hg
    refine ⟨?_,source_scalar_upper
      ((ENNReal.toReal_le_toReal (by norm_num) hsTop).mp (by simpa using hs.le))
      hsTop hp hm hn g dX hg⟩
    intro Ω _inst μ f D a ha hf
    exact hLower Ω μ p m n hp hm hn g dX hg f D a ha hf
  · obtain ⟨C,hC,hupper⟩ := exists_source_m1_l1_upper
    exact ⟨C,hC,fun p n hp hn g dX hg =>
      ⟨source_m1_l1_lower hp hn g dX hg,hupper p n hp hn g dX hg⟩⟩
  · refine ⟨L1FiniteDistortion.obstructionConstant,HilbertUpper.sharpLsUpperConstant,
      L1FiniteDistortion.obstructionConstant_pos,HilbertUpper.sharpLsUpperConstant_pos,?_⟩
    intro p n hp hn g dX hg
    refine ⟨source_m2_l1_lower hp hn g dX hg,?_⟩
    have h := source_scalar_upper (s:=1) (by norm_num) (by norm_num) hp (Or.inr rfl) hn g dX hg
    simpa only [show ProfileExponent (1 : ℝ≥0∞)=(1 : ℝ)/4 by norm_num [ProfileExponent]] using h
/-- The actual source configurations in the SAME literal Euclidean model
that carries the pulled-back complete metric. -/
def euclideanConfiguration (p m n : ℕ) : Set (Space (p+2*m+2)) :=
  (EuclideanRealization.diffeomorph p m) ⁻¹' SourceConfiguration p m n

def configurationEquiv (p m n : ℕ) :
    euclideanConfiguration p m n≃SourceConfiguration p m n where
  toFun x := ⟨EuclideanRealization.diffeomorph p m x.val,x.property⟩
  invFun y := ⟨(EuclideanRealization.diffeomorph p m).symm y.val,by
    change EuclideanRealization.diffeomorph p m
      ((EuclideanRealization.diffeomorph p m).symm y.val)∈SourceConfiguration p m n
    simpa only [Diffeomorph.apply_symm_apply] using y.property⟩
  left_inv x := Subtype.ext ((EuclideanRealization.diffeomorph p m).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((EuclideanRealization.diffeomorph p m).apply_symm_apply y.val)

theorem configuration_isometry (p m n : ℕ)
    (x y : euclideanConfiguration p m n) :
    @dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist
      (configurationEquiv p m n x).val (configurationEquiv p m n y).val=
        @dist (Space (p+2*m+2)) (EuclideanRealization.metricSpace p m).toDist x.val y.val :=
  (EuclideanRealization.metricSpace_dist_eq p m x.val y.val).symm

theorem configuration_card (p m n : ℕ) :
    Nat.card (euclideanConfiguration p m n)=Nat.card (SourceConfiguration p m n) :=
  Nat.card_congr (configurationEquiv p m n)

theorem euclidean_log_card {p m n : ℕ} (hm : m=1 ∨ m=2) (hn : 2≤n) :
    Real.log (n : ℝ)≤Real.log (Nat.card (euclideanConfiguration p m n) : ℝ) ∧
      Real.log (Nat.card (euclideanConfiguration p m n) : ℝ)≤500*Real.log (n : ℝ) := by
  rw [configuration_card,source_configuration_eq_actual]
  exact HilbertVertical.orbitConfiguration_log_card_comparison hm hn

theorem quarter_power_transfer {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (huv : u≤500*v) :
    u^((1 : ℝ)/4)≤500*v^((1 : ℝ)/4) := by
  have hc : (500 : ℝ)^((1 : ℝ)/4)≤500 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤500)
        (by norm_num : (1 : ℝ)/4≤1)
  calc
    _≤(500*v)^((1 : ℝ)/4) := Real.rpow_le_rpow hu huv (by norm_num)
    _=(500 : ℝ)^((1 : ℝ)/4)*v^((1 : ℝ)/4) := Real.mul_rpow (by norm_num) hv
    _≤_ := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hv _)

theorem euclidean_finite_geometry {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) :
    FiniteGeometry (@dist (Space (p+2*m+2)) (EuclideanRealization.metricSpace p m).toDist)
      (euclideanConfiguration p m) := by
  have hfun : (fun n => Nat.card (euclideanConfiguration p m n))=
      (fun n => Nat.card (HilbertVertical.orbitConfiguration p m n)) := by
    funext n
    rw [configuration_card,source_configuration_eq_actual]
  refine ⟨?_,?_,?_⟩
  · intro n
    have hs : (SourceConfiguration p m n).Finite := by
      rw [source_configuration_eq_actual]
      exact HilbertVertical.orbitConfiguration_finite p m n
    exact Set.Finite.preimage (EuclideanRealization.diffeomorph p m).injective.injOn hs
  · rw [hfun]
    exact HilbertVertical.orbitConfiguration_card_tendsto p hm
  · intro L
    have hsep : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)/30000) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hsep.eventually (eventually_ge_atTop L),eventually_ge_atTop (2 : ℕ)] with n hLn hn
    intro x hx y hy hxy
    have hx' : EuclideanRealization.diffeomorph p m x∈HilbertVertical.orbitConfiguration p m n := by
      rw [←source_configuration_eq_actual]
      exact hx
    have hy' : EuclideanRealization.diffeomorph p m y∈HilbertVertical.orbitConfiguration p m n := by
      rw [←source_configuration_eq_actual]
      exact hy
    have hne : EuclideanRealization.diffeomorph p m x≠EuclideanRealization.diffeomorph p m y :=
      fun h => hxy ((EuclideanRealization.diffeomorph p m).injective h)
    have hb := HilbertVertical.orbitConfiguration_separated hp hm hn hx' hy' hne
    change L≤@dist _ (EuclideanRealization.metricSpace p m).toDist x y
    rw [EuclideanRealization.metricSpace_dist_eq]
    exact hLn.trans hb

theorem euclidean_sharp_hilbert {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) :
    SharpHilbertFamily.{u,v}
      (@dist (Space (p+2*m+2)) (EuclideanRealization.metricSpace p m).toDist)
      (euclideanConfiguration p m) (HilbertVertical.hilbertObstructionConstant/500)
      HilbertUpper.sharpLsUpperConstant := by
  intro n hn
  have hlog := euclidean_log_card (p:=p) hm hn
  have hnlog : 0≤Real.log (n : ℝ) := (Lattice.log_nat_pos hn).le
  have hcardlog : 0≤Real.log (Nat.card (euclideanConfiguration p m n) : ℝ) := hnlog.trans hlog.1
  have hpw := quarter_power_transfer hcardlog hnlog hlog.2
  have hlower : (HilbertVertical.hilbertObstructionConstant/500)*
      Real.log (Nat.card (euclideanConfiguration p m n) : ℝ)^((1 : ℝ)/4)≤
        HilbertVertical.hilbertObstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4) := by
    have h := mul_le_mul_of_nonneg_left hpw
      (div_nonneg HilbertVertical.hilbertObstructionConstant_pos.le (by norm_num : (0 : ℝ)≤500))
    exact h.trans_eq (by ring)
  refine ⟨hilbert_lower_mono hlower
    (hilbert_lower_transport (configurationEquiv p m n) (configuration_isometry p m n)
      (source_hilbert_lower hp hm hn)),?_⟩
  have hpaper := (Cartesian.source_lemma_2_1 hp hm).1
  have hs := source_scalar_upper (s:=2) (by norm_num) (by norm_num) hp hm hn
    (Cartesian.riemannianMetric p m) (Cartesian.cartesianMetricSpace p m) hpaper
  have hs' : ScalarUpper
      (@dist (Cartesian.Space p m) (Cartesian.cartesianMetricSpace p m).toDist)
      (SourceConfiguration p m n) 2
      (HilbertUpper.sharpLsUpperConstant*Real.log (n : ℝ)^((1 : ℝ)/4)) := by
    simpa only [show ProfileExponent (2 : ℝ≥0∞)=(1 : ℝ)/4 by norm_num [ProfileExponent]] using hs
  have hu := scalar_upper_transport (configurationEquiv p m n) (configuration_isometry p m n) hs'
  apply scalar_upper_mono
    (fun x y => @dist_nonneg _ (EuclideanRealization.metricSpace p m).toPseudoMetricSpace x y) ?_ hu
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnlog hlog.1 (by norm_num)) HilbertUpper.sharpLsUpperConstant_pos.le

theorem euclidean_sharp_l1 {p : ℕ} (hp : 9≤p) :
    SharpL1Family.{u}
      (@dist (Space (p+2*2+2)) (EuclideanRealization.metricSpace p 2).toDist)
      (euclideanConfiguration p 2) (L1FiniteDistortion.obstructionConstant/500)
      HilbertUpper.sharpLsUpperConstant := by
  intro n hn
  have hlog := euclidean_log_card (p:=p) (Or.inr rfl) hn
  have hnlog : 0≤Real.log (n : ℝ) := (Lattice.log_nat_pos hn).le
  have hcardlog : 0≤Real.log (Nat.card (euclideanConfiguration p 2 n) : ℝ) := hnlog.trans hlog.1
  have hpw := quarter_power_transfer hcardlog hnlog hlog.2
  have hlower : (L1FiniteDistortion.obstructionConstant/500)*
      Real.log (Nat.card (euclideanConfiguration p 2 n) : ℝ)^((1 : ℝ)/4)≤
        L1FiniteDistortion.obstructionConstant*Real.log (n : ℝ)^((1 : ℝ)/4) := by
    have h := mul_le_mul_of_nonneg_left hpw
      (div_nonneg L1FiniteDistortion.obstructionConstant_pos.le (by norm_num : (0 : ℝ)≤500))
    exact h.trans_eq (by ring)
  have hpaper := (Cartesian.source_lemma_2_1 hp (Or.inr rfl)).1
  refine ⟨scalar_lower_mono hlower
    (scalar_lower_transport (configurationEquiv p 2 n) (configuration_isometry p 2 n)
      (source_m2_l1_lower hp hn (Cartesian.riemannianMetric p 2)
        (Cartesian.cartesianMetricSpace p 2) hpaper)),?_⟩
  have hs := source_scalar_upper (s:=1) (by norm_num) (by norm_num) hp (Or.inr rfl) hn
    (Cartesian.riemannianMetric p 2) (Cartesian.cartesianMetricSpace p 2) hpaper
  have hs' : ScalarUpper
      (@dist (Cartesian.Space p 2) (Cartesian.cartesianMetricSpace p 2).toDist)
      (SourceConfiguration p 2 n) 1
      (HilbertUpper.sharpLsUpperConstant*Real.log (n : ℝ)^((1 : ℝ)/4)) := by
    simpa only [show ProfileExponent (1 : ℝ≥0∞)=(1 : ℝ)/4 by norm_num [ProfileExponent]] using hs
  have hu := scalar_upper_transport (configurationEquiv p 2 n) (configuration_isometry p 2 n) hs'
  apply scalar_upper_mono
    (fun x y => @dist_nonneg _ (EuclideanRealization.metricSpace p 2).toPseudoMetricSpace x y) ?_ hu
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hnlog hlog.1 (by norm_num)) HilbertUpper.sharpLsUpperConstant_pos.le
theorem euclidean_complete_positive {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) :
    CompletePositiveMetric (EuclideanRealization.metric p m) (EuclideanRealization.metricSpace p m) :=
  ⟨EuclideanRealization.metricSpace_complete p m,EuclideanRealization.metricSpace_topology p m,
    EuclideanRealization.metricSpace_edist_eq p m,EuclideanRealization.positiveRicci hp hm⟩

theorem euclidean_noqi_hilbert {p m : ℕ} (hp : 9≤p) (hm : m=1 ∨ m=2) :
    NoQuasiIsometricHilbert.{u,v}
      (@dist (Space (p+2*m+2)) (EuclideanRealization.metricSpace p m).toDist) := by
  intro 𝕜 H _instK _instN _instH
  exact EuclideanRealization.no_quasi_isometric_hilbert (𝕜:=𝕜) (H:=H) hp hm

theorem euclidean_noqi_l1 {p : ℕ} (hp : 9≤p) :
    NoQuasiIsometricL1.{u}
      (@dist (Space (p+2*2+2)) (EuclideanRealization.metricSpace p 2).toDist) := by
  intro Ω _inst μ
  rintro ⟨f,A,B,hA,hB,hf⟩
  apply L1NonembeddingSnowflake.no_quasi_isometric_l1 μ hp
  refine ⟨fun x => f ((EuclideanRealization.diffeomorph p 2).symm x),A,B,hA,hB,?_⟩
  intro x y
  have h := hf ((EuclideanRealization.diffeomorph p 2).symm x)
    ((EuclideanRealization.diffeomorph p 2).symm y)
  simpa only [EuclideanRealization.metricSpace_dist_eq,Diffeomorph.apply_symm_apply] using h

/-- Actual arbitrary proper limits, with one absolute constant BEFORE
dimensions, moving marks, rescaling sequences and target spaces. -/
theorem exists_uniform_proper_limit_bound :
    ∃C : ℝ,1≤C ∧ ∀(p m : ℕ),p≠0 →
      AllProperLimitsEmbed.{w}
        (@dist (Space (p+2*m+2)) (EuclideanRealization.metricSpace p m).toDist) C := by
  obtain ⟨C,hC,hall⟩ := EuclideanRealization.all_proper_limits_absolute_euclidean_embedding
  refine ⟨C,hC,?_⟩
  intro p m hp R hR hRtop q Y dY hY y0 hy
  letI : MetricSpace Y := dY
  letI : ProperSpace Y := hY
  have hseq : EuclideanRealization.SequenceCommonAmbient p m R hR q dY y0 := hy
  exact hall p m hp R hR hRtop q Y y0 hseq

/-- The fixed-point target exists, is proper, is independent of the fixed
source point and receives EVERY original positive divergent scale sequence. -/
theorem fixed_basepoint_limit {p m : ℕ} (hp : p≠0) :
    FixedBasepointLimitExists
      (@dist (Space (p+2*m+2)) (EuclideanRealization.metricSpace p m).toDist) := by
  refine ⟨Blowdown.LimitSpace m,Blowdown.limitMetric m,Blowdown.limitBasepoint m,
    Blowdown.limitProper m,?_⟩
  intro o R hR hRtop
  have hinv : Tendsto (fun i : ℕ => (R i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hRtop
  have hratio : Tendsto
      (fun i : ℕ => Real.sqrt (Cartesian.radiusSquared (EuclideanRealization.diffeomorph p m o))/R i)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => Real.sqrt (Cartesian.radiusSquared (EuclideanRealization.diffeomorph p m o)))
        atTop (𝓝 (Real.sqrt (Cartesian.radiusSquared (EuclideanRealization.diffeomorph p m o))))).mul hinv
    simpa only [div_eq_mul_inv,mul_zero] using h
  have hs := Blowdown.full_finite_ratio_common_ambient hp R hR hRtop
    (fun _ => EuclideanRealization.diffeomorph p m o) hratio
  have hc : EuclideanRealization.SequenceCommonAmbient p m R hR (fun _ => o)
      (Blowdown.limitMetric m) (Blowdown.limitBasepoint m) :=
    (EuclideanRealization.sequence_common_ambient_iff p m R hR (fun _ => o)
      (Blowdown.limitMetric m) (Blowdown.limitBasepoint m)).mpr hs
  exact hc

theorem open_and_finite_m1 (C : ℝ)
    (hLimits : ∀(p m : ℕ),p≠0 →
      AllProperLimitsEmbed.{w}
        (@dist (Space (p+2*m+2)) (EuclideanRealization.metricSpace p m).toDist) C)
    (d : ℕ) (hd : 13≤d) :
    OpenAndFiniteExample.{u,v,w} d C
      (HilbertVertical.hilbertObstructionConstant/500) HilbertUpper.sharpLsUpperConstant
      (L1FiniteDistortion.obstructionConstant/500) HilbertUpper.sharpLsUpperConstant false := by
  let p := d-4
  have hp : 9≤p := by dsimp only [p];omega
  have hdim : p+2*1+2=d := by dsimp only [p];omega
  rw [←hdim]
  refine ⟨EuclideanRealization.metric p 1,EuclideanRealization.metricSpace p 1,
    euclideanConfiguration p 1,euclidean_complete_positive hp (Or.inl rfl),
    euclidean_noqi_hilbert hp (Or.inl rfl),hLimits p 1 (by omega),
    fixed_basepoint_limit (by omega : p≠0),euclidean_finite_geometry hp (Or.inl rfl),
    euclidean_sharp_hilbert hp (Or.inl rfl),?_⟩
  intro h
  cases h

theorem open_and_finite_m2 (C : ℝ)
    (hLimits : ∀(p m : ℕ),p≠0 →
      AllProperLimitsEmbed.{w}
        (@dist (Space (p+2*m+2)) (EuclideanRealization.metricSpace p m).toDist) C)
    (d : ℕ) (hd : 15≤d) :
    OpenAndFiniteExample.{u,v,w} d C
      (HilbertVertical.hilbertObstructionConstant/500) HilbertUpper.sharpLsUpperConstant
      (L1FiniteDistortion.obstructionConstant/500) HilbertUpper.sharpLsUpperConstant true := by
  let p := d-6
  have hp : 9≤p := by dsimp only [p];omega
  have hdim : p+2*2+2=d := by dsimp only [p];omega
  rw [←hdim]
  refine ⟨EuclideanRealization.metric p 2,EuclideanRealization.metricSpace p 2,
    euclideanConfiguration p 2,euclidean_complete_positive hp (Or.inr rfl),
    euclidean_noqi_hilbert hp (Or.inr rfl),hLimits p 2 (by omega),
    fixed_basepoint_limit (by omega : p≠0),euclidean_finite_geometry hp (Or.inr rfl),
    euclidean_sharp_hilbert hp (Or.inr rfl),?_⟩
  intro _h
  exact ⟨euclidean_noqi_l1 hp,euclidean_sharp_l1 hp⟩

/-- Joint full Theorems1.1 and1.3. No endpoint, source-model, limit, finite
configuration, asymptotic or metric conclusion is assumed. -/
theorem source_open_and_finite_result : FullOpenAndFiniteResult.{u,v,w} := by
  obtain ⟨C,hC,hLimits⟩ := exists_uniform_proper_limit_bound
  refine ⟨C,HilbertVertical.hilbertObstructionConstant/500,HilbertUpper.sharpLsUpperConstant,
    L1FiniteDistortion.obstructionConstant/500,HilbertUpper.sharpLsUpperConstant,hC,
    div_pos HilbertVertical.hilbertObstructionConstant_pos (by norm_num),
    HilbertUpper.sharpLsUpperConstant_pos,
    div_pos L1FiniteDistortion.obstructionConstant_pos (by norm_num),
    HilbertUpper.sharpLsUpperConstant_pos,?_,?_⟩
  · exact open_and_finite_m1 C hLimits
  · exact open_and_finite_m2 C hLimits

theorem open_and_finite_implies_main (h : FullOpenAndFiniteResult.{u,v,w}) :
    FullMainResult.{u,v,w} := by
  obtain ⟨C,cH,CH,c1,C1,hC,_hcH,_hCH,_hc1,_hC1,hm1,hm2⟩ := h
  refine ⟨C,hC,?_,?_⟩
  · intro d hd
    obtain ⟨g,dX,E,hg,hH,hLimits,hFixed,_hGeometry,_hSharp,hL1⟩ := hm1 d hd
    exact ⟨g,dX,hg,hH,hLimits,hFixed,fun h => (hL1 h).1⟩
  · intro d hd
    obtain ⟨g,dX,E,hg,hH,hLimits,hFixed,_hGeometry,_hSharp,hL1⟩ := hm2 d hd
    exact ⟨g,dX,hg,hH,hLimits,hFixed,fun h => (hL1 h).1⟩

theorem source_theorem_1_1 : FullMainResult.{u,v,w} :=
  open_and_finite_implies_main source_open_and_finite_result

/-- This joint form deliberately keeps the SAME metric witnesses as
Theorem1.1, rather than asserting finite obstructions on unrelated examples. -/
theorem source_theorem_1_3 : FullOpenAndFiniteResult.{u,v,w} :=
  source_open_and_finite_result

end
end RicciVerification.MainSubmission

#print axioms RicciVerification.MainSubmission.source_configuration_eq_actual
#print axioms RicciVerification.MainSubmission.scalar_upper_mono
#print axioms RicciVerification.MainSubmission.scalar_upper_transport
#print axioms RicciVerification.MainSubmission.scalar_lower_transport
#print axioms RicciVerification.MainSubmission.hilbert_lower_transport
#print axioms RicciVerification.MainSubmission.hilbert_lower_mono
#print axioms RicciVerification.MainSubmission.scalar_lower_mono
#print axioms RicciVerification.MainSubmission.source_scalar_upper
#print axioms RicciVerification.MainSubmission.source_hilbert_lower
#print axioms RicciVerification.MainSubmission.source_m1_l1_lower
#print axioms RicciVerification.MainSubmission.source_m2_l1_lower
#print axioms RicciVerification.MainSubmission.exists_source_m1_l1_upper
#print axioms RicciVerification.MainSubmission.source_proposition_7_1
#print axioms RicciVerification.MainSubmission.euclideanConfiguration
#print axioms RicciVerification.MainSubmission.configurationEquiv
#print axioms RicciVerification.MainSubmission.configuration_isometry
#print axioms RicciVerification.MainSubmission.configuration_card
#print axioms RicciVerification.MainSubmission.euclidean_log_card
#print axioms RicciVerification.MainSubmission.quarter_power_transfer
#print axioms RicciVerification.MainSubmission.euclidean_finite_geometry
#print axioms RicciVerification.MainSubmission.euclidean_sharp_hilbert
#print axioms RicciVerification.MainSubmission.euclidean_sharp_l1
#print axioms RicciVerification.MainSubmission.euclidean_complete_positive
#print axioms RicciVerification.MainSubmission.euclidean_noqi_hilbert
#print axioms RicciVerification.MainSubmission.euclidean_noqi_l1
#print axioms RicciVerification.MainSubmission.exists_uniform_proper_limit_bound
#print axioms RicciVerification.MainSubmission.fixed_basepoint_limit
#print axioms RicciVerification.MainSubmission.open_and_finite_m1
#print axioms RicciVerification.MainSubmission.open_and_finite_m2
#print axioms RicciVerification.MainSubmission.source_open_and_finite_result
#print axioms RicciVerification.MainSubmission.open_and_finite_implies_main
#print axioms RicciVerification.MainSubmission.source_theorem_1_1
#print axioms RicciVerification.MainSubmission.source_theorem_1_3