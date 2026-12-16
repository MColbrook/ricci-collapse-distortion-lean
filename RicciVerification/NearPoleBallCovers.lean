module

public import RicciVerification.NearOriginBallCovers
public import RicciVerification.BlowdownSourceNormalization

/-! True uniform half-radius covers for every source ball whose center
has radial coordinate at most L times its radius. Genuine surjective
ambient isometries remove arbitrary Heisenberg coordinates and angle;
no homogeneity or all-centers covering hypothesis is assumed.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace RicciVerification.Cartesian
noncomputable section

 theorem near_pole_uniform_half_covers (p m : ℕ) {L : ℝ} (hL : 0≤L) :
    ∃N : ℕ,∀q : Space p m,∀r : ℝ,0<r → Real.sqrt (radiusSquared q)≤L*r →
      ∃centers : Finset (Space p m),centers.card≤N ∧
        ∀x : Space p m,@dist (Space p m) (cartesianMetricSpace p m).toDist q x<r →
          ∃z∈centers,@dist (Space p m) (cartesianMetricSpace p m).toDist x z<r/2 := by
  classical
  letI : PseudoMetricSpace (Space p m) := (cartesianMetricSpace p m).toPseudoMetricSpace
  obtain ⟨N,hN⟩ := near_origin_uniform_half_covers p m hL
  refine ⟨N,?_⟩
  intro q r hr hrad
  let nq : Space p m := Blowdown.sourceNormalize q q
  have hnq : dist (0 : Space p m) nq≤L*r := by
    change dist (0 : Space p m) (Blowdown.sourceNormalize q q)≤L*r
    rw [Blowdown.sourceNormalize_at_point]
    exact (Blowdown.canonicalRadialPoint_origin_distance_le (Real.sqrt_nonneg _)).trans hrad
  obtain ⟨C,hcard,hC⟩ := hN nq r hr hnq
  let inv (y : Space p m) : Space p m := Classical.choose (Blowdown.sourceNormalize_surjective q y)
  have hinv (y : Space p m) : Blowdown.sourceNormalize q (inv y)=y :=
    Classical.choose_spec (Blowdown.sourceNormalize_surjective q y)
  refine ⟨C.image inv,(Finset.card_image_le).trans hcard,?_⟩
  intro x hx
  have hxn : dist nq (Blowdown.sourceNormalize q x)<r := by
    change dist (Blowdown.sourceNormalize q q) (Blowdown.sourceNormalize q x)<r
    rw [Blowdown.sourceNormalize_distance]
    exact hx
  obtain ⟨z,hz,hclose⟩ := hC (Blowdown.sourceNormalize q x) hxn
  refine ⟨inv z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
  rw [←hinv z,Blowdown.sourceNormalize_distance] at hclose
  exact hclose

#print axioms near_pole_uniform_half_covers
end
end RicciVerification.Cartesian