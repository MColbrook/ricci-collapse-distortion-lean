module

public import RicciVerification.ComparisonEmbeddingMaps
public import RicciVerification.ComparisonMeridian
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-! The global source comparison embedding has height and latitude/Hopf
coordinates. Its target uses the actual Euclidean L² product norm. The
smooth latitude/Hopf block decreases the genuine comparison metric. -/
@[expose] public section
open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Bundle NNReal ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace RicciVerification.Comparison
noncomputable section
attribute [local instance] Compact.poleDimension Compact.hopfDimension Compact.angularDimension

abbrev LatitudeHopfSpace (p m : ℕ) :=
  WithLp 2 (Cartesian.AngularAmbient p × Compact.HopfAmbient m)

abbrev EmbeddingSpace (p m : ℕ) := WithLp 2 (ℝ × LatitudeHopfSpace p m)

def latitudeHopfAmbientMap {p m : ℕ} (S : ℝ) (q : Compact.Ambient p m) : LatitudeHopfSpace p m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Cartesian.AngularAmbient p) (Compact.HopfAmbient m)).symm
    (latitudeAmbientMap S q.1,q.2)

def latitudeHopfAmbientDerivative {p m : ℕ} (S : ℝ) (q : Compact.Ambient p m) :
    Compact.Ambient p m →L[ℝ] LatitudeHopfSpace p m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Cartesian.AngularAmbient p) (Compact.HopfAmbient m)).symm.toContinuousLinearMap.comp
    (((latitudeAmbientDerivative S q.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _))

theorem latitudeHopfAmbientMap_contDiff (p m : ℕ) (S : ℝ) :
    ContDiff ℝ ∞ (@latitudeHopfAmbientMap p m S) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Cartesian.AngularAmbient p) (Compact.HopfAmbient m)).symm.contDiff.comp
    (((latitudeAmbientMap_contDiff p S).comp contDiff_fst).prodMk contDiff_snd)

theorem latitudeHopfAmbientMap_hasFDerivAt {p m : ℕ} (S : ℝ) (q : Compact.Ambient p m) :
    HasFDerivAt (latitudeHopfAmbientMap S) (latitudeHopfAmbientDerivative S q) q := by
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Cartesian.AngularAmbient p) (Compact.HopfAmbient m)).symm.hasFDerivAt.comp q
    (((latitudeAmbientMap_hasFDerivAt S q.1).comp q hasFDerivAt_fst).prodMk
      hasFDerivAt_snd)

theorem latitudeHopfAmbientDerivative_energy_le {p m : ℕ} (S : ℝ)
    (q v : Compact.Ambient p m) :
    ‖latitudeHopfAmbientDerivative S q v‖^2 ≤ tensor S q v v := by
  change ‖WithLp.toLp 2 (latitudeAmbientDerivative S q.1 v.1,v.2)‖^2 ≤ _
  rw [WithLp.prod_norm_sq_eq_of_L2, tensor_apply]
  simp only [WithLp.toLp_fst,WithLp.toLp_snd]
  rw [← real_inner_self_eq_norm_sq v.2]
  have h := latitudeAmbientDerivative_energy_le S q.1 v.1
  rw [poleTensor_apply] at h
  have hd : Compact.D S (q.1,(0 : Compact.HopfAmbient 0)) = Compact.D S q := rfl
  have hk : Compact.K S (q.1,(0 : Compact.HopfAmbient 0)) = Compact.K S q := rfl
  rw [hd,hk] at h
  linarith only [h]

def latitudeHopfMap {p m : ℕ} (S : ℝ) (q : Manifold p m) : LatitudeHopfSpace p m :=
  latitudeHopfAmbientMap S (Compact.inclusion q)

theorem latitudeHopfMap_contMDiff (p m : ℕ) (S : ℝ) :
    ContMDiff (model p m) 𝓘(ℝ,LatitudeHopfSpace p m) ∞ (@latitudeHopfMap p m S) :=
  (latitudeHopfAmbientMap_contDiff p m S).contMDiff.comp (Compact.inclusion_contMDiff p m)

theorem latitudeHopfMap_mvfderiv {p m : ℕ} (S : ℝ) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    mvfderiv (model p m) (latitudeHopfMap S) q u =
      latitudeHopfAmbientDerivative S (Compact.inclusion q)
        (mvfderiv (model p m) Compact.inclusion q u) := by
  have hf := latitudeHopfAmbientMap_hasFDerivAt S (Compact.inclusion q)
  have hi := (Compact.inclusion_contMDiff p m).mdifferentiableAt (x := q) (by simp)
  change mvfderiv (model p m) (latitudeHopfAmbientMap S ∘ Compact.inclusion) q u = _
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := (Compact.inclusion : Manifold p m → Compact.Ambient p m)) (x := q) hf.differentiableAt hi,hf.fderiv]

theorem latitudeHopfMap_energy_le {p m : ℕ} {S : ℝ} (hS : 0 < S) (q : Manifold p m)
    (u : TangentSpace (model p m) q) :
    ‖mvfderiv (model p m) (latitudeHopfMap S) q u‖^2 ≤ (riemannianMetric p m S hS).inner q u u := by
  rw [latitudeHopfMap_mvfderiv S q u,riemannianMetric_inner hS q u u]
  exact latitudeHopfAmbientDerivative_energy_le S (Compact.inclusion q)
    (mvfderiv (model p m) Compact.inclusion q u)

theorem latitudeHopfMap_lipschitz {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    LipschitzWith 1 (@latitudeHopfMap p m S) := by
  letI := metricRiemannianBundle p m S hS
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  have hn : ∀ q : Manifold p m, ∀ u : TangentSpace (model p m) q,
      ‖mvfderiv (model p m) (latitudeHopfMap S) q u‖ ≤ (1 : ℝ≥0)*‖u‖ := by
    intro q u
    simp only [NNReal.coe_one,one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [(riemannianMetric p m S hS).norm_sq]
    exact latitudeHopfMap_energy_le hS q u
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hf := TauCeti.Manifold.norm_sub_le_mul_toReal_riemannianEDist
    ((latitudeHopfMap_contMDiff p m S).of_le (by simp)) hn
    (x := x) (y := y) (by rw [← pathMetricSpace_edist_eq p m S hS x y]; exact edist_ne_top _ _)
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul,← pathMetricSpace_edist_eq p m S hS x y,
    ← dist_edist] using hf

def euclideanEmbedding {p m : ℕ} (S : ℝ) (q : Manifold p m) : EmbeddingSpace p m :=
  WithLp.toLp 2 (Compact.meridianProjection S q,latitudeHopfMap S q)

theorem euclideanEmbedding_dist_sq {p m : ℕ} (S : ℝ) (x y : Manifold p m) :
    dist (euclideanEmbedding S x) (euclideanEmbedding S y)^2 =
      |Compact.meridianProjection S x-Compact.meridianProjection S y|^2+
        ‖latitudeHopfMap S x-latitudeHopfMap S y‖^2 := by
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
  simp [euclideanEmbedding,Real.norm_eq_abs]

theorem euclideanEmbedding_lipschitz {p m : ℕ} {S : ℝ} (hS : 0 < S) :
    letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
    letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
    letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
    LipschitzWith ⟨Real.sqrt 2,Real.sqrt_nonneg _⟩ (@euclideanEmbedding p m S) := by
  letI : MetricSpace (Manifold p m) := pathMetricSpace p m S hS
  letI : PseudoMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoMetricSpace
  letI : PseudoEMetricSpace (Manifold p m) := (pathMetricSpace p m S hS).toPseudoEMetricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hheight := (meridianProjection_lipschitz (p := p) (m := m) hS).dist_le_mul x y
  have hlat := (latitudeHopfMap_lipschitz (p := p) (m := m) hS).dist_le_mul x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hheight
  simp only [NNReal.coe_one,one_mul,dist_eq_norm] at hlat
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
  rw [euclideanEmbedding_dist_sq,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [sq_le_sq₀ (abs_nonneg _) dist_nonneg |>.mpr hheight,
    sq_le_sq₀ (norm_nonneg _) dist_nonneg |>.mpr hlat]

end
end RicciVerification.Comparison
