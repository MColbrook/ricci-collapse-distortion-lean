module

public import RicciVerification.L1PerimeterTransfer
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun

/-! Arbitrary-measure real L1 transfer of the discrete finite-cut inequality.
This proves the p=1,q=2 case of Naor--Young Lemma 29 by actual canonical
Bochner integration and the Euclidean triangle inequality. Finitely
supported L1 maps receive jointly finite-support representatives; neither
sigma-finiteness nor pointwise equality of arbitrary Lp representatives is
assumed. The scalar/cut bound remains an explicit premise; the unresolved
uniform m=2 NY perimeter theorem is not asserted or trusted. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Finset
open scoped BigOperators ENNReal
namespace RicciVerification.L1Perimeter
noncomputable section

variable {X T Ω : Type*} [DecidableEq X] [Fintype T] [DecidableEq T]
  [MeasurableSpace Ω] {μ : Measure Ω}

def finiteRepresentative (F : X →₀ Ω →₁[μ] ℝ) (ω : Ω) (x : X) : ℝ :=
  if x ∈ F.support then (F x) ω else 0

lemma finiteRepresentative_hasFiniteSupport (F : X →₀ Ω →₁[μ] ℝ) (ω : Ω) :
    (finiteRepresentative F ω).HasFiniteSupport := by
  apply F.support.finite_toSet.subset
  intro x hx
  by_contra h
  change finiteRepresentative F ω x ≠ 0 at hx
  have hn : x ∉ F.support := h
  exact hx (by simp only [finiteRepresentative,ite_eq_right hn])

lemma finiteRepresentative_ae (F : X →₀ Ω →₁[μ] ℝ) (x : X) :
    (fun ω => finiteRepresentative F ω x) =ᵐ[μ] F x := by
  by_cases hx : x ∈ F.support
  · exact Filter.Eventually.of_forall fun ω => by simp [finiteRepresentative,hx]
  · have hFx : F x = 0 := Finsupp.notMem_support_iff.mp hx
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with ω hω
    simp only [finiteRepresentative,if_neg hx,hFx,hω,Pi.zero_apply]

lemma finiteRepresentative_integrable (F : X →₀ Ω →₁[μ] ℝ) (x : X) :
    Integrable (fun ω => finiteRepresentative F ω x) μ :=
  (L1.integrable_coeFn (F x)).congr (finiteRepresentative_ae F x).symm

def l1EdgeVariation (E : Finset (X × X)) (F : X → Ω →₁[μ] ℝ) : ℝ :=
  ∑ e ∈ E, ‖F e.2-F e.1‖

def finiteL1VerticalVector (w : T → ℝ) (E : T → Finset (X × X))
    (F : X → Ω →₁[μ] ℝ) : EuclideanSpace ℝ T :=
  WithLp.toLp 2 fun t => Real.sqrt (w t) * l1EdgeVariation (E t) F

lemma representative_edge_integrable (F : X →₀ Ω →₁[μ] ℝ) (E : Finset (X × X)) :
    Integrable (fun ω => edgeVariation E (finiteRepresentative F ω)) μ := by
  exact integrable_finsetSum _ fun e _ =>
    ((finiteRepresentative_integrable F e.2).sub (finiteRepresentative_integrable F e.1)).abs

/-- Actual L1 edge sums are the integrals of scalar edge sums, using only
a.e. Lp subtraction and the explicitly finitely supported representative. -/
theorem l1EdgeVariation_eq_integral (F : X →₀ Ω →₁[μ] ℝ) (E : Finset (X × X)) :
    l1EdgeVariation E F = ∫ ω, edgeVariation E (finiteRepresentative F ω) ∂μ := by
  unfold l1EdgeVariation edgeVariation
  rw [integral_finsetSum _ (fun e _ =>
    ((finiteRepresentative_integrable F e.2).sub (finiteRepresentative_integrable F e.1)).abs)]
  apply Finset.sum_congr rfl
  intro e he
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (F e.2) (F e.1),
    finiteRepresentative_ae F e.2,finiteRepresentative_ae F e.1] with ω hsub hv hu
  simp only [Pi.sub_apply] at hsub
  rw [hsub,←hv,←hu,Real.norm_eq_abs]

lemma finiteVerticalVector_eq_sum_single (w : T → ℝ) (E : T → Finset (X × X)) (f : X → ℝ) :
    finiteVerticalVector w E f =
      ∑ t : T, (Real.sqrt (w t)*edgeVariation (E t) f) • (PiLp.single 2 t (1 : ℝ)) := by
  classical
  apply PiLp.ext
  intro t
  simp [finiteVerticalVector,WithLp.ofLp_sum,Finset.sum_apply,PiLp.single_apply,Pi.single_apply,mul_ite,smul_eq_mul]

lemma representative_vertical_integrable (w : T → ℝ) (E : T → Finset (X × X))
    (F : X →₀ Ω →₁[μ] ℝ) :
    Integrable (fun ω => finiteVerticalVector w E (finiteRepresentative F ω)) μ := by
  have he : (fun ω => finiteVerticalVector w E (finiteRepresentative F ω)) =
      (fun ω => ∑ t : T,
        (Real.sqrt (w t)*edgeVariation (E t) (finiteRepresentative F ω)) •
          (PiLp.single 2 t (1 : ℝ))) :=
    funext fun ω => finiteVerticalVector_eq_sum_single w E (finiteRepresentative F ω)
  rw [he]
  exact integrable_finsetSum _ fun t _ =>
    ((representative_edge_integrable F (E t)).const_mul (Real.sqrt (w t))).smul_const _

/-- Exact finite weighted vertical vector as a genuine Bochner integral. -/
theorem finiteL1VerticalVector_eq_integral (w : T → ℝ) (E : T → Finset (X × X))
    (F : X →₀ Ω →₁[μ] ℝ) :
    finiteL1VerticalVector w E F =
      ∫ ω, finiteVerticalVector w E (finiteRepresentative F ω) ∂μ := by
  apply PiLp.ext
  intro t
  have hc := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : T => ℝ) t).integral_comp_comm
    (representative_vertical_integrable w E F)
  change (∫ ω, (finiteVerticalVector w E (finiteRepresentative F ω)) t ∂μ) =
    (∫ ω, finiteVerticalVector w E (finiteRepresentative F ω) ∂μ) t at hc
  change Real.sqrt (w t)*l1EdgeVariation (E t) F = _
  rw [←hc]
  change Real.sqrt (w t)*l1EdgeVariation (E t) F =
    ∫ ω, Real.sqrt (w t)*edgeVariation (E t) (finiteRepresentative F ω) ∂μ
  rw [integral_const_mul,←l1EdgeVariation_eq_integral]

/-- The genuine scalar-to-L1 reduction, for arbitrary measure spaces and
finitely supported maps, with no change in the constant. Its premise is
the scalar estimate to be supplied by the actual m=2 perimeter proof. -/
theorem scalar_bound_implies_l1_bound (w : T → ℝ) (E : T → Finset (X × X))
    (H : Finset (X × X)) (C : ℝ)
    (hscalar : ∀ f : X → ℝ, f.HasFiniteSupport →
      ‖finiteVerticalVector w E f‖ ≤ C * edgeVariation H f)
    (F : X →₀ Ω →₁[μ] ℝ) :
    ‖finiteL1VerticalVector w E F‖ ≤ C * l1EdgeVariation H F := by
  rw [finiteL1VerticalVector_eq_integral]
  calc
    _ ≤ ∫ ω, ‖finiteVerticalVector w E (finiteRepresentative F ω)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, C * edgeVariation H (finiteRepresentative F ω) ∂μ := by
      apply integral_mono (representative_vertical_integrable w E F).norm
        ((representative_edge_integrable F H).const_mul C)
      intro ω
      exact hscalar _ (finiteRepresentative_hasFiniteSupport F ω)
    _ = _ := by rw [integral_const_mul,←l1EdgeVariation_eq_integral]

/-- Exact cut-to-arbitrary-L1 finite truncation reduction. This is a
conditional transfer theorem, not a proof of its NY perimeter premise. -/
theorem cut_bound_implies_l1_bound (w : T → ℝ) (E : T → Finset (X × X))
    (H : Finset (X × X)) (C : ℝ)
    (hcut : ∀ A : Finset X,
      ‖finiteVerticalVector w E (cutIndicator A)‖ ≤ C * edgeVariation H (cutIndicator A))
    (F : X →₀ Ω →₁[μ] ℝ) :
    ‖finiteL1VerticalVector w E F‖ ≤ C * l1EdgeVariation H F :=
  scalar_bound_implies_l1_bound w E H C
    (fun _ hf => cut_bound_implies_scalar_bound w E H C hcut hf) F

#print axioms finiteRepresentative_ae
#print axioms l1EdgeVariation_eq_integral
#print axioms finiteL1VerticalVector_eq_integral
#print axioms scalar_bound_implies_l1_bound
#print axioms cut_bound_implies_l1_bound

end
end RicciVerification.L1Perimeter
