module

public import RicciVerification.PointedCharts

/-! The pointed chart sends source zero to one fixed canonical target
point: north pole of the first unit sphere and first unit basis vector
of the Hopf sphere. This point is independent of the cap parameter S. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace RicciVerification.Pointed
noncomputable section

 def sphereBasepoint (p m : ℕ) : Compact.Manifold p m :=
    (⟨PiLp.single 2 (0 : Fin (p+2)) (1 : ℝ),
      Metric.mem_sphere.mpr ((dist_zero_right _).trans
        ((PiLp.norm_single (p := 2) (β := fun _ : Fin (p+2) => ℝ)
          (i := 0) (b := 1)).trans (norm_one : ‖(1 : ℝ)‖ = 1)))⟩,
     ⟨PiLp.single 2 (0 : Fin (m+1)) (1 : ℂ),
      Metric.mem_sphere.mpr ((dist_zero_right _).trans
        ((PiLp.norm_single (p := 2) (β := fun _ : Fin (m+1) => ℂ)
          (i := 0) (b := 1)).trans (norm_one : ‖(1 : ℂ)‖ = 1)))⟩)

 theorem hopfCoordinates_zero (p m : ℕ) :
    hopfCoordinates (0 : Cartesian.Space p m) = 0 := by
  simp [hopfCoordinates,HeisenbergHopf.coordinates,HeisenbergHopf.shearScalar]

 theorem sphereMap_zero (p m : ℕ) (S : ℝ) (hS : 0 < S) :
    sphereMap p m S hS 0 = sphereBasepoint p m := by
  apply Prod.ext
  · apply Subtype.ext
    ext i
    change PoleRegularity.poleAmbient p (S⁻¹,firstLinear p m 0) i =
      (PiLp.single 2 (0 : Fin (p+2)) (1 : ℝ) : Compact.PoleAmbient p) i
    rw [map_zero]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [PoleRegularity.poleAmbient,PoleRegularity.argument,PiLp.single_apply]
    · simp [PoleRegularity.poleAmbient,PiLp.single_apply]
  · apply Subtype.ext
    ext i
    change HopfBlowup.ambientMap (Compact.κ S) (hopfCoordinates (0 : Cartesian.Space p m)) i =
      (PiLp.single 2 (0 : Fin (m+1)) (1 : ℂ) : Compact.HopfAmbient m) i
    rw [hopfCoordinates_zero]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [HopfBlowup.ambientMap,HopfBlowup.phase,HopfBlowup.denominator,
        HopfBlowup.affineVector,PiLp.single_apply]
    · simp [HopfBlowup.ambientMap,HopfBlowup.phase,HopfBlowup.denominator,
        HopfBlowup.affineVector,PiLp.single_apply]

 theorem sphereMap_basepoint_independent (p m : ℕ) (S T : ℝ)
    (hS : 0 < S) (hT : 0 < T) : sphereMap p m S hS 0 = sphereMap p m T hT 0 := by
  rw [sphereMap_zero,sphereMap_zero]

#print axioms sphereMap_zero
#print axioms sphereMap_basepoint_independent

end
end RicciVerification.Pointed
