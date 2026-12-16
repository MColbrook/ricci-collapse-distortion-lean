module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform comparison of actual finite-dimensional bilinear fields.
The unit-sphere argument extends the project's positive_isCoercive proof;
compact minima, continuous evaluation and operator-norm estimates reuse
Mathlib contributors' canonical proofs (pinned revision a7bad5ae42e320dcf36ebf887120108d5239c727,
Apache-2.0). No metric convergence or geometric conclusion is assumed. -/
@[expose] public section
open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace RicciVerification.Geometry
noncomputable section

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Genuine positivity on a compact base gives a uniform coercive constant
for the original norm. Empty bases and the zero vector space are included. -/
theorem compact_bilinear_coercivity {K : Set X} (hK : IsCompact K)
    (A : X → E →L[ℝ] E →L[ℝ] ℝ) (hA : ContinuousOn A K)
    (hpos : ∀ q ∈ K, ∀ v : E, v ≠ 0 → 0 < A q v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ K, ∀ v : E, c * ‖v‖^2 ≤ A q v v := by
  by_cases hKne : K.Nonempty
  · rcases subsingleton_or_nontrivial E with hE | hE
    · letI : Subsingleton E := hE
      refine ⟨1,by norm_num,?_⟩
      intro q hq v
      have hv : v = 0 := Subsingleton.elim _ _
      simp [hv]
    · letI : Nontrivial E := hE
      have hB : ContinuousOn (fun z : X × E => A z.1) (K ×ˢ Metric.sphere (0 : E) 1) :=
        hA.comp continuous_fst.continuousOn (fun z hz => hz.1)
      have hc : ContinuousOn (fun z : X × E => A z.1 z.2 z.2)
          (K ×ˢ Metric.sphere (0 : E) 1) :=
        (hB.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
      have hs : (Metric.sphere (0 : E) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr (by norm_num)
      obtain ⟨z0,hz0,hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
        (hKne.prod hs) hc
      have hv0norm : ‖z0.2‖ = 1 := by
        simpa only [Metric.mem_sphere,dist_zero_right] using hz0.2
      have hv0ne : z0.2 ≠ 0 := by intro hz; simp [hz] at hv0norm
      refine ⟨A z0.1 z0.2 z0.2,hpos z0.1 hz0.1 z0.2 hv0ne,?_⟩
      intro q hq v
      by_cases hv : v = 0
      · simp [hv]
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),hn]
      have hm := hmin (show (q,‖v‖⁻¹ • v) ∈ K ×ˢ Metric.sphere (0 : E) 1 from ⟨hq,hu⟩)
      change A z0.1 z0.2 z0.2 ≤ A q (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at hm
      simp only [map_smul,smul_apply,smul_eq_mul] at hm
      have hh := mul_le_mul_of_nonneg_right hm (mul_self_nonneg ‖v‖)
      convert hh using 1
      · ring
      · field_simp [hn]
  · refine ⟨1,by norm_num,?_⟩
    intro q hq
    exact (hKne ⟨q,hq⟩).elim

/-- The diagonal error is controlled by the genuine bilinear operator norm. -/
theorem bilinear_diagonal_sub_bound (A B : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    |B v v-A v v| ≤ ‖B-A‖ * ‖v‖^2 := by
  calc
    _ = ‖((B-A) v) v‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖(B-A) v‖ * ‖v‖ := ((B-A) v).le_opNorm v
    _ ≤ (‖B-A‖ * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((B-A).le_opNorm v) (norm_nonneg v)
    _ = _ := by ring

/-- Actual relative quadratic bounds follow from a uniform coercive lower
bound and a small operator-norm error; no symmetry assumption is needed. -/
theorem bilinear_relative_bounds (A B : E →L[ℝ] E →L[ℝ] ℝ) {c ε : ℝ}
    (hε : 0 ≤ ε) (hc : ∀ v : E, c * ‖v‖^2 ≤ A v v)
    (herr : ‖B-A‖ ≤ ε*c) (v : E) :
    (1-ε)*A v v ≤ B v v ∧ B v v ≤ (1+ε)*A v v := by
  have hb := bilinear_diagonal_sub_bound A B v
  have he := mul_le_mul_of_nonneg_right herr (sq_nonneg ‖v‖)
  have hp := mul_le_mul_of_nonneg_left (hc v) hε
  have hfull : |B v v-A v v| ≤ ε*A v v := by nlinarith only [hb,he,hp]
  rcases abs_le.mp hfull with ⟨hl,hu⟩
  constructor <;> nlinarith only [hl,hu]

/-- Uniform C0 convergence on a compact base implies eventual relative
bounds for every tangent vector at every point of that same compact set. -/
theorem compact_bilinear_eventual_relative_bounds {ι : Type*} {l : Filter ι}
    {K : Set X} (hK : IsCompact K) (A : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ContinuousOn A K) (hpos : ∀ q ∈ K, ∀ v : E, v ≠ 0 → 0 < A q v v)
    (B : ι → X → E →L[ℝ] E →L[ℝ] ℝ)
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in l, ∀ q ∈ K, ‖B t q-A q‖ ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ q ∈ K, ∀ v : E,
      (1-ε)*A q v v ≤ B t q v v ∧ B t q v v ≤ (1+ε)*A q v v := by
  obtain ⟨c,hc,hcoerc⟩ := compact_bilinear_coercivity hK A hA hpos
  filter_upwards [hconv (ε*c) (mul_pos hε hc)] with t ht
  intro q hq v
  exact bilinear_relative_bounds (A q) (B t q) hε.le (hcoerc q hq) (ht q hq) v

/-- The canonical uniform-convergence predicate gives the same eventual
bounds, directly usable with the checked smooth slice-limit theorem. -/
theorem compact_tensor_bounds_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {K : Set X} (hK : IsCompact K) (A : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ContinuousOn A K) (hpos : ∀ q ∈ K, ∀ v : E, v ≠ 0 → 0 < A q v v)
    (B : ι → X → E →L[ℝ] E →L[ℝ] ℝ)
    (hconv : TendstoUniformlyOn B A l K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ q ∈ K, ∀ v : E,
      (1-ε)*A q v v ≤ B t q v v ∧ B t q v v ≤ (1+ε)*A q v v := by
  apply compact_bilinear_eventual_relative_bounds hK A hA hpos B _ hε
  intro δ hδ
  have he : ∀ᶠ t in l, ∀ q ∈ K, dist (A q) (B t q) < δ :=
    (Metric.uniformity_basis_dist.tendstoUniformlyOn_iff_of_uniformity).mp hconv δ hδ
  filter_upwards [he] with t ht
  intro q hq
  have hd := ht q hq
  rw [dist_comm] at hd
  have hdist : dist (B t q) (A q) = ‖B t q - A q‖ := dist_eq_norm (B t q) (A q)
  exact (hdist ▸ hd).le

#print axioms compact_bilinear_coercivity
#print axioms bilinear_diagonal_sub_bound
#print axioms bilinear_relative_bounds
#print axioms compact_bilinear_eventual_relative_bounds
#print axioms compact_tensor_bounds_of_tendstoUniformlyOn

end
end RicciVerification.Geometry
