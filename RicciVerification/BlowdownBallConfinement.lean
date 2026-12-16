module

public import RicciVerification.BlowdownRescaledMetric
public import RicciVerification.OrbitDistance

/-! Uniform Cartesian confinement for genuine blowdown metric balls.
Every coordinate estimate comes from the actual source path-distance bound
and the exact proved rescaling identity. The radial near-minimizer argument
adapts Pointed.firstLinear_norm_le_of_dist_lt to the one radial coordinate;
the underlying kernel-checked path estimate is reused from Completeness.
No assumed geodesic, distance limit or completed-space comparison is used. -/
@[expose] public section
open Bundle Manifold Filter
open scoped ContDiff ENNReal Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace RicciVerification.Blowdown
noncomputable section

 theorem radial_abs_le_of_dist_lt {m : ℕ} {q : Reduced.Space m} {T : ℝ}
    (hd : @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist 0 q<T) :
    |Reduced.radial q|≤T := by
  letI := Cartesian.cartesianRiemannianBundle 0 m
  letI : PseudoMetricSpace (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toPseudoMetricSpace
  letI : Dist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toDist
  letI : EDist (Reduced.Space m) := (Cartesian.cartesianMetricSpace 0 m).toEDist
  have hT : 0<T := lt_of_le_of_lt dist_nonneg hd
  have hed : riemannianEDist 𝓘(ℝ,Reduced.Space m) (0 : Reduced.Space m) q<ENNReal.ofReal T := by
    rw [←Cartesian.cartesianMetricSpace_edist_eq,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr hd
  obtain ⟨γ,h0,h1,hγ,hlen,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (by norm_num : (0 : ℝ)<1)
  have henergy : (∫⁻ s in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.sqrt (Cartesian.metricTensor (γ s) (deriv γ s) (deriv γ s))))≤
        ENNReal.ofReal T := by
    rw [←Cartesian.pathELength_eq_tensor_integral]
    exact hlen.le
  have hb := Cartesian.curve_from_zero_radial_bound γ (contMDiff_iff_contDiff.mp hγ) h0
    (show (1 : ℝ)∈Set.Icc 0 1 by constructor <;> norm_num) hT.le henergy
  have hs : (Reduced.radial q)^2≤T^2 := by
    simpa [Cartesian.radiusSquared,Reduced.radial,h1] using hb
  exact (sq_le_sq₀ (abs_nonneg _) hT.le).mp (by simpa only [sq_abs] using hs)

 def horizontalBox (T R : ℝ) : ℝ := T/horizontalRatio R T
 def centralBox (m : ℕ) (T R : ℝ) : ℝ :=
    T/centralRatio R T+(m : ℝ)*coupling R*T^2/(horizontalRatio R T)^2

 /-- Exact coordinate bounds for an actual open ball in the rescaled path metric. -/
 theorem rescaled_coordinate_bounds_of_dist_lt {m : ℕ} {R T : ℝ} (hR : 0<R)
    {q : Reduced.Space m}
    (hd : @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 q<T) :
    |Reduced.radial q|≤T ∧ (∀i : Fin m,|q.2.1 i|≤horizontalBox T R) ∧
      (∀i : Fin m,|q.2.2.1 i|≤horizontalBox T R) ∧ |q.2.2.2|≤centralBox m T R := by
  have hd0 : @dist (Reduced.Space m) (Cartesian.cartesianMetricSpace 0 m).toDist 0 (rescaling m R q)<R*T := by
    rw [rescaledMetricSpace_dist hR,ContinuousLinearMap.map_zero] at hd
    exact (div_lt_iff₀ hR).mp hd |>.trans_eq (mul_comm T R)
  have hcoord := Cartesian.Orbit.coordinate_bounds_of_dist_lt hd0
  have hrad := radial_abs_le_of_dist_lt hd0
  rw [rescaling_radial,abs_mul,abs_of_pos hR] at hrad
  have hA := paperA_pos R
  have hAT := paperA_pos (R*T)
  have hB := paperB_pos R
  have hBT := paperB_pos (R*T)
  refine ⟨by nlinarith,?_,?_,?_⟩
  · intro i
    have h := hcoord.1 i
    simp only [rescaling_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (div_pos hR hA)] at h
    have hh := mul_le_mul_of_nonneg_left h (div_nonneg hA.le hR.le)
    convert hh using 1
    · field_simp [hR.ne',hA.ne'] <;> ring
    · unfold horizontalBox horizontalRatio
      field_simp [hR.ne',hA.ne',hAT.ne'] <;> ring
  · intro i
    have h := hcoord.2.1 i
    simp only [rescaling_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (div_pos hR hA)] at h
    have hh := mul_le_mul_of_nonneg_left h (div_nonneg hA.le hR.le)
    convert hh using 1
    · field_simp [hR.ne',hA.ne'] <;> ring
    · unfold horizontalBox horizontalRatio
      field_simp [hR.ne',hA.ne',hAT.ne'] <;> ring
  · have h := hcoord.2.2
    simp only [rescaling_apply,abs_mul,abs_of_pos (div_pos hR hB)] at h
    have hh := mul_le_mul_of_nonneg_left h (div_nonneg hB.le hR.le)
    convert hh using 1
    · field_simp [hR.ne',hB.ne'] <;> ring
    · unfold centralBox horizontalRatio centralRatio coupling
      field_simp [hR.ne',hA.ne',hAT.ne',hB.ne',hBT.ne'] <;> ring

 theorem horizontalRatio_tendsto {T : ℝ} (hT : 0<T) :
    Tendsto (fun R : ℝ => horizontalRatio R T) atTop (𝓝 1) :=
    (horizontalRatio_tendstoUniformlyOn (K := {T}) isCompact_singleton
      (by intro x hx; change 0<x; rw [Set.mem_singleton_iff.mp hx]; exact hT)).tendsto_at (Set.mem_singleton T)

 theorem centralRatio_tendsto {T : ℝ} (hT : 0<T) :
    Tendsto (fun R : ℝ => centralRatio R T) atTop (𝓝 T⁻¹) :=
    (centralRatio_tendstoUniformlyOn (K := {T}) isCompact_singleton
      (by intro x hx; change 0<x; rw [Set.mem_singleton_iff.mp hx]; exact hT)).tendsto_at (Set.mem_singleton T)

 theorem horizontalBox_tendsto {T : ℝ} (hT : 0<T) :
    Tendsto (horizontalBox T) atTop (𝓝 T) := by
  change Tendsto (fun R : ℝ => T/horizontalRatio R T) atTop (𝓝 T)
  simpa only [horizontalBox,Pi.div_def,div_one] using (show Tendsto (fun _ : ℝ => T) atTop (𝓝 T) from tendsto_const_nhds).div (horizontalRatio_tendsto hT) one_ne_zero

 theorem centralBox_tendsto (m : ℕ) {T : ℝ} (hT : 0<T) :
    Tendsto (centralBox m T) atTop (𝓝 (T^2)) := by
  change Tendsto (fun R : ℝ => T/centralRatio R T+(m : ℝ)*coupling R*T^2/(horizontalRatio R T)^2) atTop (𝓝 (T^2))
  have hh := ((show Tendsto (fun _ : ℝ => T) atTop (𝓝 T) from tendsto_const_nhds).div (centralRatio_tendsto hT) (inv_ne_zero hT.ne')).add
    (((coupling_tendsto_zero.const_mul (m : ℝ)).mul_const (T^2)).div
      ((horizontalRatio_tendsto hT).pow 2) (by norm_num))
  simpa [centralBox,Pi.div_def,Pi.add_def,Pi.mul_def,Pi.pow_apply,div_inv_eq_mul,pow_two] using hh

 def ballBoxBound (T : ℝ) : ℝ := max T (max (2*T) (2*T^2))

 /-- Actual metric balls are uniformly confined; the bound is independent of R. -/
 theorem rescaled_ball_eventually_norm_le (m : ℕ) {T : ℝ} (hT : 0<T) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀q : Reduced.Space m,
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 q<T → ‖q‖≤ballBoxBound T := by
  have hX := (horizontalBox_tendsto hT).eventually (gt_mem_nhds (show T<2*T by linarith))
  have hZ := (centralBox_tendsto m hT).eventually (gt_mem_nhds (show T^2<2*T^2 by nlinarith [sq_pos_of_pos hT]))
  filter_upwards [hX,hZ] with R hX hZ hR q hd
  obtain ⟨hr,hx,hy,hz⟩ := rescaled_coordinate_bounds_of_dist_lt hR hd
  have hBT : T≤ballBoxBound T := le_max_left _ _
  have hBX : 2*T≤ballBoxBound T := (le_max_left _ _).trans (le_max_right _ _)
  have hBZ : 2*T^2≤ballBoxBound T := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0≤ballBoxBound T := hT.le.trans hBT
  have hu : ‖q.1‖≤ballBoxBound T := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    have hi : i=(0 : Fin (0+1)) := by apply Fin.ext; omega
    simpa only [Real.norm_eq_abs,hi,Reduced.radial] using hr.trans hBT
  have hqx : ‖q.2.1‖≤ballBoxBound T := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    simpa only [Real.norm_eq_abs] using (hx i).trans (hX.le.trans hBX)
  have hqy : ‖q.2.2.1‖≤ballBoxBound T := by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro i
    simpa only [Real.norm_eq_abs] using (hy i).trans (hX.le.trans hBX)
  have hqz : ‖q.2.2.2‖≤ballBoxBound T := by
    simpa only [Real.norm_eq_abs] using hz.trans (hZ.le.trans hBZ)
  simpa only [Prod.norm_def,max_le_iff] using And.intro hu (And.intro hqx (And.intro hqy hqz))

 def confinedRegion (m : ℕ) (δ T : ℝ) : Set (Reduced.Space m) :=
    {q | ‖q‖≤ballBoxBound T}∩{q | δ≤Reduced.radial q}

 theorem confinedRegion_isCompact (m : ℕ) (δ T : ℝ) : IsCompact (confinedRegion m δ T) :=
    (Cartesian.euclidean_norm_sublevel_isCompact (p := 0) (m := m) (ballBoxBound T)).inter_right
      (isClosed_le continuous_const (Cartesian.du 0 m 0).continuous)

 /-- The actual ball portion away from the boundary lies in one compact
 positive-radius set, so the proved tensor limit applies uniformly there. -/
 theorem rescaled_ball_eventually_relative_bounds (m : ℕ) {δ T ε : ℝ}
    (hδ : 0<δ) (hT : 0<T) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀hR : 0<R,∀q : Reduced.Space m,
      @dist (Reduced.Space m) (rescaledMetricSpace m R hR).toDist 0 q<T → δ≤Reduced.radial q →
        ∀v : Reduced.Space m,(1-ε)*limitTensor m q v v≤rescaledTensor m R q v v ∧
          rescaledTensor m R q v v≤(1+ε)*limitTensor m q v v := by
  have hK := rescaledTensor_eventually_relative_bounds (confinedRegion_isCompact m δ T)
    (fun q hq => hδ.trans_le hq.2) hε
  filter_upwards [rescaled_ball_eventually_norm_le m hT,hK] with R hbox htensor hR q hd hq v
  exact htensor q ⟨hbox hR q hd,hq⟩ v

#print axioms radial_abs_le_of_dist_lt
#print axioms rescaled_coordinate_bounds_of_dist_lt
#print axioms horizontalBox_tendsto
#print axioms centralBox_tendsto
#print axioms rescaled_ball_eventually_norm_le
#print axioms confinedRegion_isCompact
#print axioms rescaled_ball_eventually_relative_bounds

end
end RicciVerification.Blowdown
