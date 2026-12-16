module

public import RicciVerification.FarNormalizedCoordinates
public import RicciVerification.IndexedCoordinateCovers
public import RicciVerification.NearPoleBallCovers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual uniform finite half-radius covers for the whole paper metric.
The far-center proof uses one fixed compact normalized coordinate box;
the near-center proof was established separately through true origin
ball covers. Genuine surjective source isometries handle all basepoints.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace RicciVerification.Cartesian
noncomputable section

 theorem far_pole_zero_group_uniform_half_covers (p m : ℕ) (hp : p≠0) :
    ∃N : ℕ,∀o : Space p m,∀T : ℝ,0<T → o.2=0 → 2*T≤Real.sqrt (radiusSquared o) →
      ∃centers : Finset (Space p m),centers.card≤N ∧
        ∀x : Space p m,@dist (Space p m) (cartesianMetricSpace p m).toDist o x<T →
          ∃z∈centers,@dist (Space p m) (cartesianMetricSpace p m).toDist x z<T/2 := by
  let I := {w : Space p m × ℝ | 0<w.2 ∧ w.1.2=0 ∧ 2*w.2≤Real.sqrt (radiusSquared w.1)}
  let C : ℝ := farCellConstant p m
  have hC : 0≤C := by dsimp [C,farCellConstant,farSpatialConstant];positivity
  let η : ℝ := 1/(4*(C+1))
  have hden : 0<4*(C+1) := by positivity
  have hη : 0<η := one_div_pos.mpr hden
  have hprod : η*(4*(C+1))=1 := div_mul_cancel₀ 1 hden.ne'
  have hcell : C*η<1/2 := by nlinarith only [hprod,hη]
  obtain ⟨N,hN⟩ := Geometry.uniform_covers_of_indexed_compact_coordinates
    (dX := cartesianMetricSpace p m) (dY := inferInstance)
    (fun w : I => w.val.1) (fun w : I => w.val.2)
    (Metric.closedBall (0 : ℝ × Space p m) (4+(m : ℝ)/20))
    (isCompact_closedBall _ _) (fun w : I => farCoordinates w.val.1 w.val.2)
    hη (by norm_num : (0:ℝ)<1/2)
    (by
      intro w q hq
      simpa only [Metric.mem_closedBall,dist_zero_right] using
        farCoordinates_norm_bound w.property.1 w.val.1 q w.property.2.1 w.property.2.2 hq)
    (by
      intro w x y hx hy hd
      have hn : ‖farCoordinates w.val.1 w.val.2 y-farCoordinates w.val.1 w.val.2 x‖≤η := by
        rw [dist_comm,dist_eq_norm] at hd
        exact hd.le
      have hb := farCoordinates_distance_control hp w.property.1 w.val.1 x y
        w.property.2.1 w.property.2.2 hx hy hn
      have hs := mul_lt_mul_of_pos_left hcell w.property.1
      exact hb.trans_lt (by simpa only [C,mul_comm] using hs))
  refine ⟨N,?_⟩
  intro o T hT ho hfar
  obtain ⟨centers,hcard,_hinside,hcover⟩ := hN (⟨(o,T),hT,ho,hfar⟩ : I)
  refine ⟨centers,hcard,?_⟩
  intro x hx
  obtain ⟨z,hz,hclose⟩ := hcover x hx
  exact ⟨z,hz,by simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul,mul_one] using hclose⟩

 theorem far_pole_uniform_half_covers (p m : ℕ) (hp : p≠0) :
    ∃N : ℕ,∀q : Space p m,∀T : ℝ,0<T → 2*T≤Real.sqrt (radiusSquared q) →
      ∃centers : Finset (Space p m),centers.card≤N ∧
        ∀x : Space p m,@dist (Space p m) (cartesianMetricSpace p m).toDist q x<T →
          ∃z∈centers,@dist (Space p m) (cartesianMetricSpace p m).toDist x z<T/2 := by
  classical
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  obtain ⟨N,hN⟩ := far_pole_zero_group_uniform_half_covers p m hp
  refine ⟨N,?_⟩
  intro q T hT hfar
  let nq : Space p m := Blowdown.sourceNormalize q q
  have hzero : nq.2=0 := by
    change (Blowdown.sourceNormalize q q).2=0
    rw [Blowdown.sourceNormalize_at_point,Blowdown.canonicalRadialPoint,Blowdown.axisSection_apply]
    rfl
  have hrad : Real.sqrt (radiusSquared nq)=Real.sqrt (radiusSquared q) := by
    change Real.sqrt (radiusSquared (Blowdown.sourceNormalize q q))=_
    rw [Blowdown.sourceNormalize_at_point,Blowdown.canonicalRadialPoint,Blowdown.axisSection_radiusSquared]
    dsimp only [Blowdown.radialRay,Reduced.radial]
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  obtain ⟨C,hcard,hC⟩ := hN nq T hT hzero (by rw [hrad];exact hfar)
  let inv (y : Space p m) : Space p m := Classical.choose (Blowdown.sourceNormalize_surjective q y)
  have hinv (y : Space p m) : Blowdown.sourceNormalize q (inv y)=y :=
    Classical.choose_spec (Blowdown.sourceNormalize_surjective q y)
  refine ⟨C.image inv,(Finset.card_image_le).trans hcard,?_⟩
  intro x hx
  have hxn : dist nq (Blowdown.sourceNormalize q x)<T := by
    change dist (Blowdown.sourceNormalize q q) (Blowdown.sourceNormalize q x)<T
    rw [Blowdown.sourceNormalize_distance]
    exact hx
  obtain ⟨z,hz,hclose⟩ := hC (Blowdown.sourceNormalize q x) hxn
  refine ⟨inv z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
  rw [←hinv z,Blowdown.sourceNormalize_distance] at hclose
  exact hclose

 theorem source_uniform_half_covers (p m : ℕ) (hp : p≠0) :
    ∃N : ℕ,∀q : Space p m,∀T : ℝ,0<T →
      ∃centers : Finset (Space p m),centers.card≤N ∧
        ∀x : Space p m,@dist (Space p m) (cartesianMetricSpace p m).toDist q x<T →
          ∃z∈centers,@dist (Space p m) (cartesianMetricSpace p m).toDist x z<T/2 := by
  obtain ⟨N0,h0⟩ := near_pole_uniform_half_covers p m (by norm_num : (0:ℝ)≤2)
  obtain ⟨N1,h1⟩ := far_pole_uniform_half_covers p m hp
  refine ⟨max N0 N1,?_⟩
  intro q T hT
  by_cases hnear : Real.sqrt (radiusSquared q)≤2*T
  · obtain ⟨C,hcard,hC⟩ := h0 q T hT hnear
    exact ⟨C,hcard.trans (le_max_left _ _),hC⟩
  · obtain ⟨C,hcard,hC⟩ := h1 q T hT (le_of_lt (lt_of_not_ge hnear))
    exact ⟨C,hcard.trans (le_max_right _ _),hC⟩

#print axioms far_pole_zero_group_uniform_half_covers
#print axioms far_pole_uniform_half_covers
#print axioms source_uniform_half_covers
end
end RicciVerification.Cartesian
