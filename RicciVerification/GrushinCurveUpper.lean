module

public import RicciVerification.GrushinCurveEndpointUpper

/-! A genuine uniform square-root upper modulus for the recursively constructed
source curves. Actual neighboring cell endpoints and the exact similarities
supply the bound. No metric bound is assumed of the fixed point. -/
@[expose] public section
noncomputable section
open Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
namespace RicciVerification.Grushin.Wu

theorem sourceCurveLimit_band_start_sq (k : CurveKind) (j : Fin 49) (t : CurveTime)
    (ht : t∈curveBand j) :
    (dist (sourceCurveLimit.val k t) (curveChild k j 0))^2 ≤
      19600*((t : ℝ)-(j.val : ℝ)/49) := by
  let τ := curveBandTime j ⟨t,ht⟩
  have hi := sourceCurveLimit_start_sq_upper (curveChildKind k j) τ
  have hτ : (τ : ℝ)=49*(t : ℝ)-(j.val : ℝ) := rfl
  rw [hτ] at hi
  rw [sourceCurveLimit_selfsimilar k j t ht,curveChild_dist,div_pow]
  change (dist (sourceCurveLimit.val (curveChildKind k j) τ) 0)^2/7^2 ≤ _
  norm_num only [show (7 : ℝ)^2=49 by norm_num]
  nlinarith

theorem sourceCurveLimit_band_end_sq (k : CurveKind) (j : Fin 49) (t : CurveTime)
    (ht : t∈curveBand j) :
    (dist (sourceCurveLimit.val k t)
      (curveChild k j (curveEndpoint (curveChildKind k j))))^2 ≤
      19600*(((j.val : ℝ)+1)/49-(t : ℝ)) := by
  let τ := curveBandTime j ⟨t,ht⟩
  have hi := sourceCurveLimit_end_sq_upper (curveChildKind k j) τ
  have hτ : (τ : ℝ)=49*(t : ℝ)-(j.val : ℝ) := rfl
  rw [hτ] at hi
  rw [sourceCurveLimit_selfsimilar k j t ht,curveChild_dist,div_pow]
  change (dist (sourceCurveLimit.val (curveChildKind k j) τ)
    (curveEndpoint (curveChildKind k j)))^2/7^2 ≤ _
  norm_num only [show (7 : ℝ)^2=49 by norm_num]
  nlinarith

theorem sourceCurveLimit_adjacent_sq (k : CurveKind) {i j : Fin 49}
    (hji : j.val=i.val+1) (s t : CurveTime) (hst : (s : ℝ) ≤ (t : ℝ))
    (hs : s∈curveBand i) (ht : t∈curveBand j) :
    (dist (sourceCurveLimit.val k s) (sourceCurveLimit.val k t))^2 ≤
      40000*((t : ℝ)-(s : ℝ)) := by
  let q := curveChild k i (curveEndpoint (curveChildKind k i))
  have h1 := sourceCurveLimit_band_end_sq k i s hs
  have h2 := sourceCurveLimit_band_start_sq k j t ht
  rw [←curveChild_consecutive_seam k hji] at h2
  rw [hji,Nat.cast_add,Nat.cast_one] at h2
  have hd := dist_triangle (sourceCurveLimit.val k s) q (sourceCurveLimit.val k t)
  rw [dist_comm q] at hd
  have hnon := dist_nonneg (x:=sourceCurveLimit.val k s) (y:=sourceCurveLimit.val k t)
  have hdsq : (dist (sourceCurveLimit.val k s) (sourceCurveLimit.val k t))^2 ≤
      (dist (sourceCurveLimit.val k s) q+dist (sourceCurveLimit.val k t) q)^2 :=
    pow_le_pow_left₀ hnon hd 2
  change (dist (sourceCurveLimit.val k s) q)^2 ≤ _ at h1
  change (dist (sourceCurveLimit.val k t) q)^2 ≤ _ at h2
  nlinarith [sq_nonneg (dist (sourceCurveLimit.val k s) q-dist (sourceCurveLimit.val k t) q)]

private theorem pair_sq_large (k : CurveKind) (s t : CurveTime)
    (hst : (1/49 : ℝ) ≤ (t : ℝ)-(s : ℝ)) :
    (dist (sourceCurveLimit.val k s) (sourceCurveLimit.val k t))^2 ≤
      40000*((t : ℝ)-(s : ℝ)) := by
  have hd := curveParent_dist_le k (sourceCurveLimit_mem_parent k s) (sourceCurveLimit_mem_parent k t)
  have hdsq := pow_le_pow_left₀ dist_nonneg hd 2
  nlinarith

theorem sourceCurveLimit_different_band_sq (k : CurveKind) {i j : Fin 49} (hij : i≠j)
    (s t : CurveTime) (hst : (s : ℝ)<(t : ℝ))
    (hs : s∈curveBand i) (ht : t∈curveBand j) :
    (dist (sourceCurveLimit.val k s) (sourceCurveLimit.val k t))^2 ≤
      40000*((t : ℝ)-(s : ℝ)) := by
  have hv : i.val<j.val := by
    by_contra hn
    have he : j.val+1 ≤ i.val := by
      have hh : i.val≠j.val := fun h => hij (Fin.ext h)
      omega
    have hh : (j.val : ℝ)+1 ≤ (i.val : ℝ) := by exact_mod_cast he
    linarith [hs.1,ht.2]
  by_cases ha : j.val=i.val+1
  · exact sourceCurveLimit_adjacent_sq k ha s t hst.le hs ht
  · have hg : i.val+2 ≤ j.val := by omega
    have hg' : (i.val : ℝ)+2 ≤ (j.val : ℝ) := by exact_mod_cast hg
    apply pair_sq_large k s t
    linarith [hs.2,ht.1]

theorem sourceCurveLimit_pair_sq_of_scale (n : ℕ) (k : CurveKind) (s t : CurveTime)
    (hst : (s : ℝ)<(t : ℝ))
    (hscale : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ (t : ℝ)-(s : ℝ)) :
    (dist (sourceCurveLimit.val k s) (sourceCurveLimit.val k t))^2 ≤
      40000*((t : ℝ)-(s : ℝ)) := by
  induction n generalizing k s t with
  | zero =>
    apply pair_sq_large k s t
    simpa only [zero_add,pow_one] using hscale
  | succ n ih =>
    obtain ⟨i,hi⟩ := Set.iUnion_eq_univ_iff.1 curveBand_cover s
    obtain ⟨j,hj⟩ := Set.iUnion_eq_univ_iff.1 curveBand_cover t
    by_cases hij : i=j
    · subst j
      let σ := curveBandTime i ⟨s,hi⟩
      let τ := curveBandTime i ⟨t,hj⟩
      have hsub : (τ : ℝ)-(σ : ℝ)=49*((t : ℝ)-(s : ℝ)) := by
        dsimp [τ,σ,curveBandTime]
        ring
      have hστ : (σ : ℝ)<(τ : ℝ) := by rw [←sub_pos,hsub]; linarith
      have hscaled : (1 : ℝ)/(49 : ℝ)^(n+1) ≤ (τ : ℝ)-(σ : ℝ) := by
        rw [hsub]
        apply (div_le_iff₀ (by positivity : (0:ℝ)<(49:ℝ)^(n+1))).mpr
        have hm : 1 ≤ ((t : ℝ)-(s : ℝ))*((49 : ℝ)^(n+1)*49) := by
          apply (div_le_iff₀ (by positivity : (0:ℝ)<(49:ℝ)^(n+1)*49)).mp
          simpa only [pow_succ] using hscale
        nlinarith
      have hd := ih (curveChildKind k i) σ τ hστ hscaled
      rw [hsub] at hd
      rw [sourceCurveLimit_selfsimilar k i s hi,sourceCurveLimit_selfsimilar k i t hj,
        curveChild_dist,div_pow]
      change (dist (sourceCurveLimit.val (curveChildKind k i) σ)
        (sourceCurveLimit.val (curveChildKind k i) τ))^2/7^2 ≤ _
      norm_num only [show (7 : ℝ)^2=49 by norm_num]
      nlinarith
    · exact sourceCurveLimit_different_band_sq k hij s t hst hi hj

/-- Actual uniform square-root upper modulus, with no excluded diagonal. -/
theorem sourceCurveLimit_sq_upper (k : CurveKind) (s t : CurveTime) :
    (dist (sourceCurveLimit.val k s) (sourceCurveLimit.val k t))^2 ≤
      40000*|(t : ℝ)-(s : ℝ)| := by
  wlog hst : (s : ℝ) ≤ (t : ℝ) generalizing s t
  · simpa only [dist_comm,abs_sub_comm] using this t s (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  by_cases he : s=t
  · subst t
    simp
  · have hlt : (s : ℝ)<(t : ℝ) := lt_of_le_of_ne hst (fun h => he (Subtype.ext h))
    have hp : 0<(t : ℝ)-(s : ℝ) := sub_pos.mpr hlt
    have hle : (t : ℝ)-(s : ℝ) ≤ 1 := by linarith [t.property.2,s.property.1]
    obtain ⟨n,hn,_⟩ := exists_nat_pow_near_of_lt_one hp hle
      (by norm_num : (0:ℝ)<1/49) (by norm_num : (1/49:ℝ)<1)
    apply sourceCurveLimit_pair_sq_of_scale n k s t hlt
    simpa only [one_div_pow] using hn.le

end RicciVerification.Grushin.Wu
end
