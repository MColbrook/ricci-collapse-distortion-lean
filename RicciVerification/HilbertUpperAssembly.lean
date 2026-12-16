module

public import RicciVerification.HilbertUpperLp
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-! Concrete scalar real `L^s` realization of a finite `ℓ^s` sum of
finite Hilbert images. The Gaussian linear isometry, disjoint indicator
norm formula and Bochner Fubini isometry are reused from the Tau Ceti
contributors' Apache-2.0 modules at pinned revision
c7c4564a2d2b8569c6b0b754ab2de02515355909. No representation or norm estimate
is assumed. The resulting measure is the product of finite counting
measure with the standard real Gaussian measure. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace RicciVerification.HilbertUpper
noncomputable section

abbrev GaussianLp (s : ℝ≥0∞) := Lp ℝ s (gaussianReal 0 1)

theorem finite_complex_hilbert_lp_model {X H : Type*} [Finite X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hsTop : s ≠ ∞) (F : X → H) :
    ∃ G : X → GaussianLp s, ∀ x y, ‖G y - G x‖ = ‖F y - F x‖ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨N, f, hf⟩ := finite_real_euclidean_model F
  obtain ⟨J⟩ := Measure.exists_linearIsometry_Lp_real_of_nullSingleton
    (gaussianReal 0 1) (EuclideanSpace ℝ (Fin N)) hsTop
  refine ⟨J ∘ f, ?_⟩
  intro x y
  simpa only [Function.comp_apply, ← J.map_sub, J.norm_map] using hf x y

section Counting
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {s : ℝ≥0∞} [Fact (1 ≤ s)]

def countAssembly (v : PiLp s (fun _ : ι => GaussianLp s)) :
    Lp (GaussianLp s) s (Measure.count : Measure ι) :=
  ∑ i, indicatorConstLp s (measurableSet_singleton i)
    (by simp : (Measure.count : Measure ι) {i} ≠ ∞) (v i)

theorem countAssembly_sub (v w : PiLp s (fun _ : ι => GaussianLp s)) :
    countAssembly (v - w) = countAssembly v - countAssembly w := by
  unfold countAssembly
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [indicatorConstLp_sub]
  rfl

theorem norm_countAssembly (hsTop : s ≠ ∞) (v : PiLp s (fun _ : ι => GaussianLp s)) :
    ‖countAssembly v‖ = ‖v‖ := by
  classical
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  have hsR := ENNReal.toReal_pos hs0 hsTop
  have hd : Pairwise (Function.onFun Disjoint (fun i : ι => ({i} : Set ι))) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr hij
  rw [countAssembly, TauCeti.norm_sum_indicatorConstLp hs0 hsTop
    (fun i => measurableSet_singleton i) (fun i => by simp) hd]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_mul]
  exact (PiLp.norm_eq_sum hsR v).symm

def scalarAssembly (hsTop : s ≠ ∞) (v : PiLp s (fun _ : ι => GaussianLp s)) :
    Lp ℝ s ((Measure.count : Measure ι).prod (gaussianReal 0 1)) :=
  (Lp.curryEquiv ℝ ℝ (Measure.count : Measure ι) (gaussianReal 0 1) hsTop).symm (countAssembly v)

theorem scalarAssembly_pair_norm (hsTop : s ≠ ∞) (v w : PiLp s (fun _ : ι => GaussianLp s)) :
    ‖scalarAssembly hsTop v - scalarAssembly hsTop w‖ = ‖v - w‖ := by
  unfold scalarAssembly
  rw [← map_sub, LinearIsometryEquiv.norm_map, ← countAssembly_sub, norm_countAssembly hsTop]

end Counting

theorem finite_hilbert_sum_lp_model {X ι : Type*} [Finite X] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hsTop : s ≠ ∞) (F : X → PiLp s H) :
    ∃ G : X → Lp ℝ s ((Measure.count : Measure ι).prod (gaussianReal 0 1)),
      ∀ x y, ‖G y - G x‖ = ‖F y - F x‖ := by
  classical
  have hex (i : ι) : ∃ G : X → GaussianLp s,
      ∀ x y, ‖G y - G x‖ = ‖F y i - F x i‖ :=
    finite_complex_hilbert_lp_model hsTop (fun x => F x i)
  choose C hC using hex
  let V : X → PiLp s (fun _ : ι => GaussianLp s) := fun x => WithLp.toLp s (fun i => C i x)
  refine ⟨fun x => scalarAssembly hsTop (V x), ?_⟩
  intro x y
  rw [scalarAssembly_pair_norm]
  apply PiLp.norm_eq_of_forall_norm_eq
  intro i
  simpa only [PiLp.sub_apply, V, PiLp.toLp_apply] using hC i x y

theorem finite_hilbert_sum_lp_model_fin {X ι : Type*} [Finite X] [Fintype ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hsTop : s ≠ ∞) (F : X → PiLp s H) :
    ∃ G : X → Lp ℝ s ((Measure.count : Measure (Fin (Fintype.card ι))).prod (gaussianReal 0 1)),
      ∀ x y, ‖G y - G x‖ = ‖F y - F x‖ := by
  classical
  let e := Fintype.equivFin ι
  let R : X → PiLp s (fun j : Fin (Fintype.card ι) => H (e.symm j)) :=
    fun x => WithLp.toLp s (fun j => F x (e.symm j))
  obtain ⟨G, hG⟩ := finite_hilbert_sum_lp_model hsTop R
  refine ⟨G, ?_⟩
  intro x y
  rw [hG]
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  have hsR := ENNReal.toReal_pos hs0 hsTop
  rw [PiLp.norm_eq_sum hsR, PiLp.norm_eq_sum hsR]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)

#print axioms finite_complex_hilbert_lp_model
#print axioms norm_countAssembly
#print axioms scalarAssembly_pair_norm
#print axioms finite_hilbert_sum_lp_model
#print axioms finite_hilbert_sum_lp_model_fin

end
end RicciVerification.HilbertUpper
