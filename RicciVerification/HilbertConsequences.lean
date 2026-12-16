module

public import RicciVerification.HilbertStatement
public import RicciVerification.HilbertNonembedding
public import RicciVerification.MetricUniqueness

/-!
Coordinate and metric-fidelity bridges for the checked Hilbert obstruction.
All distances explicitly use the complete Riemannian metric specified by
`IsPaperMetric`. The word-ball equivalence is proved for the concrete signed
generators. The Hilbert lower bound and nonembedding proofs are reused from
this project's HilbertVertical modules, with their original attribution.
-/

@[expose] public section

open scoped ContDiff Manifold

namespace RicciVerification.LatticeData
noncomputable section

def Letter.ofLattice {m : ℕ} : Lattice.Letter m → Letter m
  | .xPos j => .xPos j
  | .xNeg j => .xNeg j
  | .yPos j => .yPos j
  | .yNeg j => .yNeg j

@[simp] theorem Letter.toLattice_ofLattice {m : ℕ} (s : Lattice.Letter m) :
    (Letter.ofLattice s).toLattice = s := by cases s <;> rfl

theorem evaluate_ofLattice {m : ℕ} (w : List (Lattice.Letter m)) :
    toLattice (evaluate (w.map Letter.ofLattice)) = Lattice.evaluate w := by
  rw [toLattice_evaluate, List.map_map]
  have hfun : Letter.toLattice ∘ Letter.ofLattice = @id (Lattice.Letter m) := by
    funext s
    exact Letter.toLattice_ofLattice s
  rw [hfun, List.map_id]

theorem ofLattice_mem_wordBall {m n : ℕ} {h : Lattice.Point m}
    (hh : h ∈ Lattice.wordBall m n) :
    (pointEquiv m).symm h ∈ wordBall m n := by
  obtain ⟨w, hw, he⟩ := hh
  refine ⟨w.map Letter.ofLattice, by simpa using hw, ?_⟩
  apply (pointEquiv m).injective
  change toLattice (evaluate (w.map Letter.ofLattice)) = pointEquiv m ((pointEquiv m).symm h)
  rw [evaluate_ofLattice, he, Equiv.apply_symm_apply]

theorem toLattice_mem_wordBall_iff {m n : ℕ} (h : Point m) :
    toLattice h ∈ Lattice.wordBall m n ↔ h ∈ wordBall m n := by
  constructor
  · intro hh
    simpa only [← pointEquiv_apply, Equiv.symm_apply_apply] using ofLattice_mem_wordBall hh
  · exact toLattice_mem_wordBall

/-- Every map on the actual finite indexed configuration obeys the Hilbert
lower bound; values outside the word ball are irrelevant. -/
theorem source_hilbert_distortion_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) ∞
      (Cartesian.Space p m)
      (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) q))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d)
    (f : Point m → H) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ h ∈ wordBall m n, ∀ k ∈ wordBall m n,
      s * @dist (Cartesian.Space p m) d.toDist (dilatedPoint p n h) (dilatedPoint p n k) ≤
        ‖f k - f h‖ ∧
      ‖f k - f h‖ ≤ D * s *
        @dist (Cartesian.Space p m) d.toDist (dilatedPoint p n h) (dilatedPoint p n k)) :
    HilbertVertical.hilbertObstructionConstant * Real.log (n : ℝ)^((1 : ℝ)/4) ≤ D := by
  obtain ⟨_, hd⟩ := Cartesian.isPaperMetric_unique g d hg
  subst d
  apply HilbertVertical.hilbert_distortion_lower_on_indices hp hm hn
    (fun h => f ((pointEquiv m).symm h)) hs
  intro h hh k hk
  have hbd := hmap ((pointEquiv m).symm h) (ofLattice_mem_wordBall hh)
    ((pointEquiv m).symm k) (ofLattice_mem_wordBall hk)
  simpa only [dilatedPoint_eq, ← pointEquiv_apply, Equiv.apply_symm_apply,
    HilbertVertical.orbitDistance] using hbd

def restrictedLift {H : Type*} [Zero H] {m n : ℕ}
    (f : {h : Point m // h ∈ wordBall m n} → H) (h : Point m) : H := by
  classical
  exact if hh : h ∈ wordBall m n then f ⟨h, hh⟩ else 0

@[simp] theorem restrictedLift_apply {H : Type*} [Zero H] {m n : ℕ}
    (f : {h : Point m // h ∈ wordBall m n} → H) (h : Point m)
    (hh : h ∈ wordBall m n) : restrictedLift f h = f ⟨h, hh⟩ := by
  simp [restrictedLift, hh]

/-- Subtype version: the map is defined only on the source word ball. -/
theorem source_indexed_hilbert_distortion_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p m n : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (hn : 2 ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Cartesian.Space p m) ∞
      (Cartesian.Space p m)
      (fun q : Cartesian.Space p m => TangentSpace 𝓘(ℝ, Cartesian.Space p m) q))
    (d : MetricSpace (Cartesian.Space p m)) (hg : Cartesian.IsPaperMetric p m g d)
    (f : {h : Point m // h ∈ wordBall m n} → H) {D s : ℝ} (hs : 0 < s)
    (hmap : ∀ h k : {h : Point m // h ∈ wordBall m n},
      s * @dist (Cartesian.Space p m) d.toDist (dilatedPoint p n h.val) (dilatedPoint p n k.val) ≤
        ‖f k - f h‖ ∧
      ‖f k - f h‖ ≤ D * s *
        @dist (Cartesian.Space p m) d.toDist (dilatedPoint p n h.val) (dilatedPoint p n k.val)) :
    HilbertVertical.hilbertObstructionConstant * Real.log (n : ℝ)^((1 : ℝ)/4) ≤ D := by
  apply source_hilbert_distortion_lower hp hm hn g d hg (restrictedLift f) hs
  intro h hh k hk
  simpa only [restrictedLift_apply f h hh, restrictedLift_apply f k hk] using
    hmap ⟨h, hh⟩ ⟨k, hk⟩

end
end RicciVerification.LatticeData

namespace RicciVerification.Cartesian
noncomputable section

/-- The full Hilbert nonembedding component for any exact paper metric. -/
theorem source_no_quasi_isometric_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p m : ℕ} (hp : 9 ≤ p) (hm : m = 1 ∨ m = 2)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Space p m) ∞ (Space p m)
      (fun q : Space p m => TangentSpace 𝓘(ℝ, Space p m) q))
    (d : MetricSpace (Space p m)) (hg : IsPaperMetric p m g d) :
    ¬ ∃ (f : Space p m → H) (A B : ℝ), 1 ≤ A ∧ 0 ≤ B ∧
      ∀ x y, @dist (Space p m) d.toDist x y / A - B ≤ ‖f y - f x‖ ∧
        ‖f y - f x‖ ≤ A * @dist (Space p m) d.toDist x y + B := by
  obtain ⟨_, hd⟩ := isPaperMetric_unique g d hg
  subst d
  exact HilbertVertical.source_no_quasi_isometric_hilbert hp hm

end
end RicciVerification.Cartesian
