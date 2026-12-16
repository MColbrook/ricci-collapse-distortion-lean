module

public import RicciVerification.MetricProductEuclidean

/-! Exact L2 distance of Euclidean times an arbitrary genuine smooth
Riemannian metric space, without completeness of the second factor.
Actual arbitrarily short C1 paths are flattened, synchronized by their
speed primitive, and the length bound is passed to the actual infimum.
The ordinary maximum product metric is not identified with this distance. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold MeasureTheory Set Filter
open scoped ContDiff ENNReal Manifold TauCeti Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Geometry
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold J 1 N]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]
  [IsRiemannianManifold J N]

/-- Every length strictly above the actual second-factor distance gives
an actual product-distance upper bound. -/
theorem riemannianEDist_euclidean_prod_le_of_lt (x x' : E) (y y' : N)
    (hne : y ≠ y') {L : ℝ} (hL : dist y y' < L) :
    Manifold.riemannianEDist ((𝓘(ℝ,E)).prod J) (x,y) (x',y') ≤
      ENNReal.ofReal (Real.sqrt ((dist x x')^2+L^2)) := by
  have hdpos : 0 < dist y y' := dist_pos.mpr hne
  have hLpos : 0 < L := hdpos.trans hL
  have he : Manifold.riemannianEDist J y y' < ENNReal.ofReal L := by
    rw [←IsRiemannianManifold.out (I := J),edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr hL
  obtain ⟨γ,hγ0,hγ1,hγ,hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt he
  obtain ⟨η,hη,hη0,hη1,hηlen,_⟩ := exists_contMDiff_pathELength_eq hγ one_ne_zero
  have hη0' : η 0=y := hη0.trans hγ0
  have hη1' : η 1=y' := hη1.trans hγ1
  let ℓ : ℝ := ∫ t in (0:ℝ)..1, ‖curveVelocity J η t‖
  have hℓn : 0 ≤ ℓ := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => norm_nonneg _)
  have hdη := Manifold.riemannianEDist_le_pathELength hη.contMDiffOn hη0' hη1' zero_le_one
  rw [←IsRiemannianManifold.out (I := J),edist_dist,
    hη.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocity isOpen_univ (subset_univ _)] at hdη
  have hdℓ : dist y y' ≤ ℓ := (ENNReal.ofReal_le_ofReal_iff hℓn).mp hdη
  have hℓpos : 0 < ℓ := hdpos.trans_le hdℓ
  rw [←hηlen,hη.contMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocity
    isOpen_univ (subset_univ _)] at hlen
  have hℓL : ℓ < L := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hℓn).mp hlen
  have hp := riemannianEDist_euclidean_prod_le_curve_length x x' hη hℓpos
  rw [hη0',hη1'] at hp
  apply hp.trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  exact add_le_add le_rfl (pow_le_pow_left₀ hℓn hℓL.le 2)

/-- Sharp upper bound without complete-space or nonzero-velocity assumptions. -/
theorem riemannianEDist_euclidean_prod_le_l2 (x x' : E) (y y' : N) :
    Manifold.riemannianEDist ((𝓘(ℝ,E)).prod J) (x,y) (x',y') ≤
      ENNReal.ofReal (Real.sqrt ((dist x x')^2+(dist y y')^2)) := by
  by_cases hne : y = y'
  · subst y'
    rw [riemannianEDist_prod_same_right,←IsRiemannianManifold.out (I := 𝓘(ℝ,E)),edist_dist]
    simp only [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq dist_nonneg]
    exact le_rfl
  · have hc : Continuous (fun ε : ℝ =>
        ENNReal.ofReal (Real.sqrt ((dist x x')^2+(dist y y'+ε)^2))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
    have ht := (hc.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simp only [add_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0,0 < ε from self_mem_nhdsWithin] with ε hε
    exact riemannianEDist_euclidean_prod_le_of_lt x x' y y' hne (by linarith)

/-- Exact limiting product distance, for an incomplete second factor as well. -/
theorem riemannianEDist_euclidean_prod_eq_l2 (x x' : E) (y y' : N) :
    Manifold.riemannianEDist ((𝓘(ℝ,E)).prod J) (x,y) (x',y') =
      ENNReal.ofReal (Real.sqrt ((dist x x')^2+(dist y y')^2)) :=
  le_antisymm (riemannianEDist_euclidean_prod_le_l2 x x' y y')
    (ofReal_l2_le_riemannianEDist_prod x x' y y')

#print axioms riemannianEDist_euclidean_prod_le_of_lt
#print axioms riemannianEDist_euclidean_prod_le_l2
#print axioms riemannianEDist_euclidean_prod_eq_l2
end
end RicciVerification.Geometry
