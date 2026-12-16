module

public import RicciVerification.L1HfiveFiniteCutEndpoint
public import RicciVerification.L1PerimeterBochner
public import RicciVerification.L1Sobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual H5 scalar and arbitrary-measure L1 endpoint, with source localization.

Author: lean_reuse_review Codex AI, expressly assigned this ONE new leaf.
The author participated in NY/CK/coarea/source strategy and authored angular,
stopping, graph/axis and other imported suppliers; these bodies and shared
derivations are excluded from the author's independent review counts.
The actual finite-cut endpoint is mathematical_review's proved supplier,
using Primary's actual model/corona profile and Source's scale transfer.

Whole-group signed coarea is adapted from the owned L1Sobolev and
L1DiscreteCoarea proofs. It retains the SAME finite nonnegative cut widths
for every right group displacement. rightBoundaryCard is the FULL translated
symmetric-difference count, exactly equal to the whole-group cut distance;
no one-sided factor or extra factor two is silently introduced.

The arbitrary-measure Bochner argument adapts the owned L1PerimeterBochner
implementation. The finite fixed start set S union (S*g^-1) contains every
potential nonzero difference of a representative supported in S. Actual
finite right edges are injected by their START coordinate. Horizontal signed
letters are summed separately, preserving indexed multiplicity. Therefore
no invalid fixed-finite-H estimate for ALL global cuts is used.

Canonical finite layer cake is the pinned TauCeti module
TauCeti.Algebra.BigOperators.Finset.LayerCake.Real (copyright2026 The Tau Ceti
contributors, Apache2). Canonical Bochner APIs retain the actual notices of
Zhouhang Zhou(2019/2020), Yury Kudryashov, Sebastien Gouezel and Remy Degenne
in Mathlib.MeasureTheory.Integral.Bochner.Basic/ContinuousLinearMap.
PiLp, Finsupp, finite sums and actual source words retain their separately
credited pinned Lean/Mathlib Apache2 original authorship. No canonical or
accepted owned implementation is edited, and no custom axiom is introduced.

One ACTUAL positive endpoint constant precedes every measure space, measure,
map, radius and truncation. Neither sigma-finiteness nor finite measure is
assumed. Exact finite-support representatives avoid pointwise assumptions
on arbitrary L1 representatives. Original right central/source-generator
orientations and 1/k^2 squared weights remain literal.

The actual source localization pays ALL central pairs with start in B_R and
k<=R^2, and bounds total horizontal energy by the original21R energy. The
final local theorem has no finite-support or NY premise. Downstream finite
distortion/nonembedding/snowflake assembly is separate.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
open scoped BigOperators ENNReal
namespace RicciVerification.L1HfiveL1Endpoint
noncomputable section
open MeasureTheory Lattice HilbertVertical L1Perimeter
attribute [local instance] Classical.propDecidable

def scalarRightVariation (f : Point 2 → ℝ) (g : Point 2) : ℝ :=
  ∑'x,|f (x*g)-f x|

def scalarHorizontalVariation (f : Point 2 → ℝ) : ℝ :=
  ∑s : Letter 2,scalarRightVariation f s.value

def scalarVerticalVector (f : Point 2 → ℝ) (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k =>
    scalarRightVariation f (central 2 ((k.val+1 : ℕ) : ℤ))/((k.val+1 : ℕ) : ℝ))

theorem signed_global_group_coarea (f : Point 2 → ℝ) (hfin : f.HasFiniteSupport) :
    ∃(I : Finset (ℝ⊕ℝ))(w : ℝ⊕ℝ → ℝ)(A : ℝ⊕ℝ → Finset (Point 2)),
      (∀i∈I,0≤ w i) ∧
      ∀g : Point 2,scalarRightVariation f g=
        ∑i∈I,w i*(rightBoundaryCard (A i) g : ℝ) := by
  obtain ⟨I,w,A,hw,hpair⟩ := signed_finite_cut_decomposition hfin
  refine ⟨I,w,A,hw,?_⟩
  intro g
  unfold scalarRightVariation
  simp_rw [hpair]
  rw [Summable.tsum_finsetSum (fun i hi =>
    Summable.mul_left (w i) (right_cut_distance_summable (A i) g))]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Summable.tsum_mul_left (w i) (right_cut_distance_summable (A i) g),
    right_cut_distance_eq_boundary]

theorem cut_bound_implies_actual_scalar_bound (C : ℝ)
    (hcut : ∀(A : Finset (Point 2))(K : ℕ),
      ‖cutVerticalVector A K‖≤ C*(horizontalBoundaryCard A : ℝ))
    (f : Point 2 → ℝ) (hfin : f.HasFiniteSupport) (K : ℕ) :
    ‖scalarVerticalVector f K‖≤ C*scalarHorizontalVariation f := by
  obtain ⟨I,w,A,hw,hOne⟩ := signed_global_group_coarea f hfin
  have henergy : scalarHorizontalVariation f=
      ∑i∈I,w i*(horizontalBoundaryCard (A i) : ℝ) := by
    simp only [scalarHorizontalVariation,hOne]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [←Finset.mul_sum]
    simp only [horizontalBoundaryCard,Nat.cast_sum]
  have hvec : scalarVerticalVector f K=∑i∈I,w i • cutVerticalVector (A i) K := by
    apply PiLp.ext
    intro k
    simp only [scalarVerticalVector,cutVerticalVector,WithLp.ofLp_sum,Finset.sum_apply,
      PiLp.smul_apply,PiLp.toLp_apply,smul_eq_mul]
    rw [hOne,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hvec]
  calc
    _≤∑i∈I,‖w i • cutVerticalVector (A i) K‖ := norm_sum_le _ _
    _=∑i∈I,w i*‖cutVerticalVector (A i) K‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul,Real.norm_of_nonneg (hw i hi)]
    _≤∑i∈I,w i*(C*(horizontalBoundaryCard (A i) : ℝ)) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hcut (A i) K) (hw i hi))
    _=C*scalarHorizontalVariation f := by
      rw [henergy,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring

def cutEndpointConstant : ℝ :=
  Classical.choose L1HfiveFiniteCutEndpoint.source_finite_cut_endpoint

theorem cutEndpointConstant_pos : 0< cutEndpointConstant :=
  (Classical.choose_spec L1HfiveFiniteCutEndpoint.source_finite_cut_endpoint).1

theorem actual_cut_endpoint (A : Finset (Point 2)) (K : ℕ) :
    ‖cutVerticalVector A K‖≤ cutEndpointConstant*(horizontalBoundaryCard A : ℝ) :=
  (Classical.choose_spec L1HfiveFiniteCutEndpoint.source_finite_cut_endpoint).2 A K

theorem source_scalar_global_endpoint (f : Point 2 → ℝ) (hfin : f.HasFiniteSupport) (K : ℕ) :
    ‖scalarVerticalVector f K‖≤ cutEndpointConstant*scalarHorizontalVariation f :=
  cut_bound_implies_actual_scalar_bound cutEndpointConstant actual_cut_endpoint f hfin K

def variationStarts (S : Finset (Point 2)) (g : Point 2) : Finset (Point 2) :=
  S∪S.image (fun x => x*g⁻¹)

def rightEdges (S : Finset (Point 2)) (g : Point 2) : Finset (Point 2×Point 2) :=
  (variationStarts S g).image (fun x => (x,x*g))

theorem variationStarts_outside {E : Type*} [Zero E] (S : Finset (Point 2))
    (f : Point 2 → E) (hf : ∀x,x∉S → f x=0) (g x : Point 2)
    (hx : x∉variationStarts S g) : f (x*g)=0 ∧ f x=0 := by
  have h0 : x∉S := fun h => hx (Finset.mem_union_left _ h)
  have h1 : x*g∉S := by
    intro h
    apply hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x*g,h,by simp [mul_assoc]⟩)
  exact ⟨hf _ h1,hf _ h0⟩

theorem scalar_variation_eq_edges (S : Finset (Point 2)) (f : Point 2 → ℝ)
    (hf : ∀x,x∉S → f x=0) (g : Point 2) :
    scalarRightVariation f g=edgeVariation (rightEdges S g) f := by
  unfold scalarRightVariation
  rw [tsum_eq_sum (s:=variationStarts S g) (fun x hx => by
    obtain ⟨h1,h0⟩ := variationStarts_outside S f hf g x hx
    rw [h1,h0,sub_self,abs_zero])]
  unfold edgeVariation rightEdges
  rw [Finset.sum_image]
  intro a _ha b _hb hab
  exact congrArg Prod.fst hab

theorem norm_variation_eq_edges {E : Type*} [NormedAddCommGroup E]
    (U : Point 2 →₀ E) (g : Point 2) :
    finsuppNormSum (latticeShift g U-U)=
      ∑e∈rightEdges U.support g,‖U e.2-U e.1‖ := by
  let d := latticeShift g U-U
  have hs : (∑'x,‖d x‖)=∑x∈d.support,‖d x‖ :=
    tsum_eq_sum (s:=d.support) (fun x hx => by
      rw [Finsupp.notMem_support_iff.mp hx,norm_zero])
  change (∑x∈d.support,‖d x‖)=_
  rw [←hs]
  simp only [d,Finsupp.sub_apply,latticeShift_apply]
  rw [tsum_eq_sum (s:=variationStarts U.support g) (fun x hx => by
    obtain ⟨h1,h0⟩ := variationStarts_outside U.support U
      (fun y hy => Finsupp.notMem_support_iff.mp hy) g x hx
    rw [h1,h0,sub_self,norm_zero])]
  unfold rightEdges
  rw [Finset.sum_image]
  intro a _ha b _hb hab
  exact congrArg Prod.fst hab

def globalL1VerticalVector {E : Type*} [NormedAddCommGroup E]
    (U : Point 2 →₀ E) (K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k =>
    finsuppNormSum (latticeShift (central 2 ((k.val+1 : ℕ) : ℤ)) U-U)/
      ((k.val+1 : ℕ) : ℝ))

section ArbitraryMeasure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem representative_scalar_variation_eq_edges
    (F : Point 2 →₀ Ω →₁[μ] ℝ) (g : Point 2) (ω : Ω) :
    scalarRightVariation (finiteRepresentative F ω) g=
      edgeVariation (rightEdges F.support g) (finiteRepresentative F ω) := by
  apply scalar_variation_eq_edges
  intro x hx
  simp only [finiteRepresentative,if_neg hx]

theorem representative_scalar_variation_integrable
    (F : Point 2 →₀ Ω →₁[μ] ℝ) (g : Point 2) :
    Integrable (fun ω => scalarRightVariation (finiteRepresentative F ω) g) μ := by
  have he : (fun ω => scalarRightVariation (finiteRepresentative F ω) g)=
      (fun ω => edgeVariation (rightEdges F.support g) (finiteRepresentative F ω)) :=
    funext (representative_scalar_variation_eq_edges F g)
  rw [he]
  exact representative_edge_integrable F (rightEdges F.support g)

theorem right_variation_eq_integral
    (F : Point 2 →₀ Ω →₁[μ] ℝ) (g : Point 2) :
    finsuppNormSum (latticeShift g F-F)=
      ∫ω,scalarRightVariation (finiteRepresentative F ω) g ∂μ := by
  rw [norm_variation_eq_edges]
  change l1EdgeVariation (rightEdges F.support g) F=_
  rw [l1EdgeVariation_eq_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω =>
    (representative_scalar_variation_eq_edges F g ω).symm)

theorem representative_scalar_horizontal_integrable (F : Point 2 →₀ Ω →₁[μ] ℝ) :
    Integrable (fun ω => scalarHorizontalVariation (finiteRepresentative F ω)) μ := by
  unfold scalarHorizontalVariation
  exact integrable_finsetSum _ (fun s _ => representative_scalar_variation_integrable F s.value)

theorem global_horizontal_eq_integral (F : Point 2 →₀ Ω →₁[μ] ℝ) :
    globalHorizontalNormSum F=
      ∫ω,scalarHorizontalVariation (finiteRepresentative F ω) ∂μ := by
  unfold globalHorizontalNormSum scalarHorizontalVariation
  rw [integral_finsetSum _ (fun s _ => representative_scalar_variation_integrable F s.value)]
  apply Finset.sum_congr rfl
  intro s _hs
  exact right_variation_eq_integral F s.value

theorem scalarVerticalVector_eq_sum_single (f : Point 2 → ℝ) (K : ℕ) :
    scalarVerticalVector f K=
      ∑k : Fin K,
        (scalarRightVariation f (central 2 ((k.val+1 : ℕ) : ℤ))/((k.val+1 : ℕ) : ℝ)) •
          PiLp.single 2 k (1 : ℝ) := by
  apply PiLp.ext
  intro k
  simp [scalarVerticalVector,WithLp.ofLp_sum,Finset.sum_apply,PiLp.single_apply,
    Pi.single_apply,mul_ite,smul_eq_mul]

theorem representative_scalar_vertical_integrable (F : Point 2 →₀ Ω →₁[μ] ℝ) (K : ℕ) :
    Integrable (fun ω => scalarVerticalVector (finiteRepresentative F ω) K) μ := by
  have he : (fun ω => scalarVerticalVector (finiteRepresentative F ω) K)=
      (fun ω => ∑k : Fin K,
        (scalarRightVariation (finiteRepresentative F ω)
          (central 2 ((k.val+1 : ℕ) : ℤ))/((k.val+1 : ℕ) : ℝ)) •
            PiLp.single 2 k (1 : ℝ)) :=
    funext (fun ω => scalarVerticalVector_eq_sum_single (finiteRepresentative F ω) K)
  rw [he]
  exact integrable_finsetSum _ (fun k _ =>
    ((representative_scalar_variation_integrable F
      (central 2 ((k.val+1 : ℕ) : ℤ))).div_const ((k.val+1 : ℕ) : ℝ)).smul_const _)

theorem globalL1VerticalVector_eq_integral (F : Point 2 →₀ Ω →₁[μ] ℝ) (K : ℕ) :
    globalL1VerticalVector F K=
      ∫ω,scalarVerticalVector (finiteRepresentative F ω) K ∂μ := by
  apply PiLp.ext
  intro k
  have hc := (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin K => ℝ) k).integral_comp_comm
    (representative_scalar_vertical_integrable F K)
  change (∫ω,(scalarVerticalVector (finiteRepresentative F ω) K) k ∂μ)=
    (∫ω,scalarVerticalVector (finiteRepresentative F ω) K ∂μ) k at hc
  change finsuppNormSum (latticeShift (central 2 ((k.val+1 : ℕ) : ℤ)) F-F)/
    ((k.val+1 : ℕ) : ℝ)=_
  rw [←hc]
  change finsuppNormSum (latticeShift (central 2 ((k.val+1 : ℕ) : ℤ)) F-F)/
      ((k.val+1 : ℕ) : ℝ)=
    ∫ω,scalarRightVariation (finiteRepresentative F ω)
      (central 2 ((k.val+1 : ℕ) : ℤ))/((k.val+1 : ℕ) : ℝ) ∂μ
  rw [integral_div,←right_variation_eq_integral]

theorem source_l1_global_endpoint (F : Point 2 →₀ Ω →₁[μ] ℝ) (K : ℕ) :
    ‖globalL1VerticalVector F K‖≤ cutEndpointConstant*globalHorizontalNormSum F := by
  rw [globalL1VerticalVector_eq_integral]
  calc
    _≤∫ω,‖scalarVerticalVector (finiteRepresentative F ω) K‖ ∂μ :=
      norm_integral_le_integral_norm _
    _≤∫ω,cutEndpointConstant*scalarHorizontalVariation (finiteRepresentative F ω) ∂μ := by
      apply integral_mono (representative_scalar_vertical_integrable F K).norm
        ((representative_scalar_horizontal_integrable F).const_mul cutEndpointConstant)
      intro ω
      exact source_scalar_global_endpoint _ (finiteRepresentative_hasFiniteSupport F ω) K
    _=cutEndpointConstant*globalHorizontalNormSum F := by
      rw [integral_const_mul,←global_horizontal_eq_integral]

end ArbitraryMeasure

def localL1VerticalVector {E : Type*} [NormedAddCommGroup E]
    (F : Point 2 → E) (R K : ℕ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun k =>
    (∑h∈wordBallFinset 2 R,‖F (h*central 2 ((k.val+1 : ℕ) : ℤ))-F h‖)/
      ((k.val+1 : ℕ) : ℝ))

theorem localL1VerticalVector_norm_sq {E : Type*} [NormedAddCommGroup E]
    (F : Point 2 → E) (R K : ℕ) :
    ‖localL1VerticalVector F R K‖^2=
      ∑k∈Finset.Ioc 0 K,
        (∑h∈wordBallFinset 2 R,‖F (h*central 2 (k : ℤ))-F h‖)^2/(k : ℝ)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [localL1VerticalVector,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,div_pow]
  let u : ℕ → ℝ := fun k =>
    (∑h∈wordBallFinset 2 R,‖F (h*central 2 (k : ℤ))-F h‖)^2/(k : ℝ)^2
  change (∑k : Fin K,u (k.val+1))=∑k∈Finset.Ioc 0 K,u k
  rw [←Finset.sum_range (fun k => u (k+1))]
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ,ih,Finset.sum_Ioc_succ_top (Nat.zero_le K)]

theorem finite_right_sum_le_global {E : Type*} [NormedAddCommGroup E]
    (U : Point 2 →₀ E) (S : Finset (Point 2)) (g : Point 2) :
    (∑h∈S,‖U (h*g)-U h‖)≤ finsuppNormSum (latticeShift g U-U) := by
  let d := latticeShift g U-U
  have hd : Summable (fun x => ‖d x‖) :=
    summable_of_ne_finset_zero (s:=d.support) (fun x hx => by
      rw [Finsupp.notMem_support_iff.mp hx,norm_zero])
  have h := hd.sum_le_tsum S (fun x _ => norm_nonneg (d x))
  have hs : (∑'x,‖d x‖)=∑x∈d.support,‖d x‖ :=
    tsum_eq_sum (s:=d.support) (fun x hx => by
      rw [Finsupp.notMem_support_iff.mp hx,norm_zero])
  rw [hs] at h
  change (∑x∈S,‖U (x*g)-U x‖)≤∑x∈d.support,‖d x‖
  calc
    _=∑x∈S,‖d x‖ := by
      apply Finset.sum_congr rfl
      intro x _hx
      simp only [d,Finsupp.sub_apply,latticeShift_apply]
    _≤_ := h

theorem localized_vector_domination {E : Type*} [NormedAddCommGroup E]
    (F : Point 2 → E) (U : Point 2 →₀ E) (R K : ℕ) (hK : K≤ R^2)
    (hpairs : ∀h∈wordBall 2 R,∀k : ℕ,k≤ R^2 →
      U (h*central 2 (k : ℤ))-U h=F (h*central 2 (k : ℤ))-F h) :
    ‖localL1VerticalVector F R K‖≤‖globalL1VerticalVector U K‖ := by
  apply finite_ltwo_norm_mono
  · intro k
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)
  · intro k
    change (∑h∈wordBallFinset 2 R,‖F (h*central 2 ((k.val+1 : ℕ) : ℤ))-F h‖)/
        ((k.val+1 : ℕ) : ℝ)≤
      finsuppNormSum (latticeShift (central 2 ((k.val+1 : ℕ) : ℤ)) U-U)/
        ((k.val+1 : ℕ) : ℝ)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _=∑h∈wordBallFinset 2 R,‖U (h*central 2 ((k.val+1 : ℕ) : ℤ))-U h‖ := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [hpairs h ((mem_wordBallFinset h).mp hh) (k.val+1) (by omega)]
      _≤_ := finite_right_sum_le_global U _ _

def l1EndpointConstant : ℝ :=
  max 1 (cutEndpointConstant*(1+120*(ballRatioConstant : ℝ)))

theorem l1EndpointConstant_one_le : 1≤ l1EndpointConstant := le_max_left _ _

theorem l1EndpointConstant_pos : 0< l1EndpointConstant :=
  zero_lt_one.trans_le l1EndpointConstant_one_le

/-- ACTUAL arbitrary-measure L1 endpoint on original source H5.
The constant was fixed before every measure, map, radius and truncation. -/
theorem source_l1_local_endpoint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : Point 2 → Ω →₁[μ] ℝ) (R K : ℕ) (hR : 1≤ R) (hK : K≤ R^2) :
    ‖localL1VerticalVector F R K‖≤ l1EndpointConstant*wordHorizontalEnergy F (21*R) := by
  obtain ⟨U,hpairs,henergy⟩ := exists_source_l1_localization (Or.inr rfl : 2=1 ∨ 2=2) hR F
  have hglobal := (localized_vector_domination F U R K hK hpairs).trans
    (source_l1_global_endpoint U K)
  have he := mul_le_mul_of_nonneg_left henergy cutEndpointConstant_pos.le
  calc
    _≤ cutEndpointConstant*globalHorizontalNormSum U := hglobal
    _≤ cutEndpointConstant*((1+120*(ballRatioConstant : ℝ))*wordHorizontalEnergy F (21*R)) := he
    _=(cutEndpointConstant*(1+120*(ballRatioConstant : ℝ)))*wordHorizontalEnergy F (21*R) := by ring
    _≤ l1EndpointConstant*wordHorizontalEnergy F (21*R) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (wordHorizontalEnergy_nonneg F _)

theorem source_l1_local_endpoint_squared
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : Point 2 → Ω →₁[μ] ℝ) (R K : ℕ) (hR : 1≤ R) (hK : K≤ R^2) :
    (∑k∈Finset.Ioc 0 K,
      (∑h∈wordBallFinset 2 R,‖F (h*central 2 (k : ℤ))-F h‖)^2/(k : ℝ)^2)≤
      l1EndpointConstant^2*(wordHorizontalEnergy F (21*R))^2 := by
  rw [←localL1VerticalVector_norm_sq]
  have h := (sq_le_sq₀ (norm_nonneg (localL1VerticalVector F R K))
    (mul_nonneg l1EndpointConstant_pos.le (wordHorizontalEnergy_nonneg F _))).mpr
      (source_l1_local_endpoint F R K hR hK)
  simpa only [mul_pow] using h

universe u
theorem exists_source_arbitrary_measure_l1_endpoint :
    ∃C : ℝ,0< C ∧ ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
      (F : Point 2 → Ω →₁[μ] ℝ) (R K : ℕ),
      1≤ R → K≤ R^2 →
        ‖localL1VerticalVector F R K‖≤ C*wordHorizontalEnergy F (21*R) := by
  refine ⟨l1EndpointConstant,l1EndpointConstant_pos,?_⟩
  intro Ω _inst μ F R K hR hK
  exact source_l1_local_endpoint F R K hR hK

end
end RicciVerification.L1HfiveL1Endpoint
end

#print axioms RicciVerification.L1HfiveL1Endpoint.scalarRightVariation
#print axioms RicciVerification.L1HfiveL1Endpoint.scalarHorizontalVariation
#print axioms RicciVerification.L1HfiveL1Endpoint.scalarVerticalVector
#print axioms RicciVerification.L1HfiveL1Endpoint.signed_global_group_coarea
#print axioms RicciVerification.L1HfiveL1Endpoint.cut_bound_implies_actual_scalar_bound
#print axioms RicciVerification.L1HfiveL1Endpoint.cutEndpointConstant
#print axioms RicciVerification.L1HfiveL1Endpoint.cutEndpointConstant_pos
#print axioms RicciVerification.L1HfiveL1Endpoint.actual_cut_endpoint
#print axioms RicciVerification.L1HfiveL1Endpoint.source_scalar_global_endpoint
#print axioms RicciVerification.L1HfiveL1Endpoint.variationStarts
#print axioms RicciVerification.L1HfiveL1Endpoint.rightEdges
#print axioms RicciVerification.L1HfiveL1Endpoint.variationStarts_outside
#print axioms RicciVerification.L1HfiveL1Endpoint.scalar_variation_eq_edges
#print axioms RicciVerification.L1HfiveL1Endpoint.norm_variation_eq_edges
#print axioms RicciVerification.L1HfiveL1Endpoint.globalL1VerticalVector
#print axioms RicciVerification.L1HfiveL1Endpoint.representative_scalar_variation_eq_edges
#print axioms RicciVerification.L1HfiveL1Endpoint.representative_scalar_variation_integrable
#print axioms RicciVerification.L1HfiveL1Endpoint.right_variation_eq_integral
#print axioms RicciVerification.L1HfiveL1Endpoint.representative_scalar_horizontal_integrable
#print axioms RicciVerification.L1HfiveL1Endpoint.global_horizontal_eq_integral
#print axioms RicciVerification.L1HfiveL1Endpoint.scalarVerticalVector_eq_sum_single
#print axioms RicciVerification.L1HfiveL1Endpoint.representative_scalar_vertical_integrable
#print axioms RicciVerification.L1HfiveL1Endpoint.globalL1VerticalVector_eq_integral
#print axioms RicciVerification.L1HfiveL1Endpoint.source_l1_global_endpoint
#print axioms RicciVerification.L1HfiveL1Endpoint.localL1VerticalVector
#print axioms RicciVerification.L1HfiveL1Endpoint.localL1VerticalVector_norm_sq
#print axioms RicciVerification.L1HfiveL1Endpoint.finite_right_sum_le_global
#print axioms RicciVerification.L1HfiveL1Endpoint.localized_vector_domination
#print axioms RicciVerification.L1HfiveL1Endpoint.l1EndpointConstant
#print axioms RicciVerification.L1HfiveL1Endpoint.l1EndpointConstant_one_le
#print axioms RicciVerification.L1HfiveL1Endpoint.l1EndpointConstant_pos
#print axioms RicciVerification.L1HfiveL1Endpoint.source_l1_local_endpoint
#print axioms RicciVerification.L1HfiveL1Endpoint.source_l1_local_endpoint_squared
#print axioms RicciVerification.L1HfiveL1Endpoint.exists_source_arbitrary_measure_l1_endpoint
