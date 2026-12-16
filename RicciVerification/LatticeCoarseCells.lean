module

public import RicciVerification.LatticeIntegerDilation
public import Mathlib.Data.Int.Lemmas
import Lean.Elab.Tactic.Omega

/-! Exact left coarse-cell decomposition in the actual integer source
group. Quotients and residues are constructed from Euclidean division,
including the central cross-term correction. Positive-scale uniqueness
uses the actual remainder bounds. Pinned Mathlib integer division proofs
(Jeremy Avigad and original contributors, Apache2) are reused. No coherent
dyadic patchwork, volume estimate or compactness result is asserted. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Finset
open scoped BigOperators
namespace RicciVerification.Lattice
noncomputable section

 def coarseCentralDividend {m : ℕ} (k : ℤ) (p : Point m) : ℤ :=
    p.z-∑j,(k*(p.x j/k))*(p.y j%k)

 def coarseQuotient {m : ℕ} (k : ℤ) (p : Point m) : Point m :=
    ⟨fun j => p.x j/k,fun j => p.y j/k,coarseCentralDividend k p/(k*k)⟩

 def coarseRemainder {m : ℕ} (k : ℤ) (p : Point m) : Point m :=
    ⟨fun j => p.x j%k,fun j => p.y j%k,coarseCentralDividend k p%(k*k)⟩

 def IsCoarseRemainder {m : ℕ} (k : ℤ) (c : Point m) : Prop :=
    (∀j,0≤c.x j ∧ c.x j<k) ∧ (∀j,0≤c.y j ∧ c.y j<k) ∧ 0≤c.z ∧ c.z<k*k

 theorem coarse_left_factorization {m : ℕ} (k : ℤ) (p : Point m) :
    integerDilate k (coarseQuotient k p)*coarseRemainder k p=p := by
  apply Point.ext
  · funext j
    have h := Int.emod_add_mul_ediv (p.x j) k
    change k*(p.x j/k)+p.x j%k=p.x j
    omega
  · funext j
    have h := Int.emod_add_mul_ediv (p.y j) k
    change k*(p.y j/k)+p.y j%k=p.y j
    omega
  · have h := Int.emod_add_mul_ediv (coarseCentralDividend k p) (k*k)
    change k*k*(coarseCentralDividend k p/(k*k))+coarseCentralDividend k p%(k*k)+
      (∑j,(k*(p.x j/k))*(p.y j%k))=p.z
    dsimp only [coarseCentralDividend] at h ⊢
    omega

 theorem coarseRemainder_isCoarse {m : ℕ} {k : ℤ} (hk : 0<k) (p : Point m) :
    IsCoarseRemainder k (coarseRemainder k p) := by
  have hmod (a b : ℤ) (hb : 0<b) : 0≤a%b ∧ a%b<b := by
    refine ⟨Int.emod_nonneg _ (ne_of_gt hb),?_⟩
    simpa only [abs_of_pos hb] using Int.emod_lt_abs a (ne_of_gt hb)
  have hkk : 0<k*k := mul_pos hk hk
  refine ⟨?_,?_,?_,?_⟩
  · intro j;exact hmod (p.x j) k hk
  · intro j;exact hmod (p.y j) k hk
  · exact (hmod (coarseCentralDividend k p) (k*k) hkk).1
  · exact (hmod (coarseCentralDividend k p) (k*k) hkk).2

 theorem coarse_left_unique {m : ℕ} {k : ℤ} (hk : 0<k)
    (p q c : Point m) (hc : IsCoarseRemainder k c)
    (hp : integerDilate k q*c=p) : coarseQuotient k p=q ∧ coarseRemainder k p=c := by
  have hk0 : k≠0 := ne_of_gt hk
  have hkk : 0<k*k := mul_pos hk hk
  have hx (j : Fin m) : p.x j/k=q.x j ∧ p.x j%k=c.x j := by
    apply (Int.ediv_emod_unique'' hk0).mpr
    have he := congrArg (fun a : Point m => a.x j) hp
    change k*q.x j+c.x j=p.x j at he
    refine ⟨by omega,(hc.1 j).1,?_⟩
    simpa only [abs_of_pos hk] using (hc.1 j).2
  have hy (j : Fin m) : p.y j/k=q.y j ∧ p.y j%k=c.y j := by
    apply (Int.ediv_emod_unique'' hk0).mpr
    have he := congrArg (fun a : Point m => a.y j) hp
    change k*q.y j+c.y j=p.y j at he
    refine ⟨by omega,(hc.2.1 j).1,?_⟩
    simpa only [abs_of_pos hk] using (hc.2.1 j).2
  have hz : coarseCentralDividend k p/(k*k)=q.z ∧ coarseCentralDividend k p%(k*k)=c.z := by
    apply (Int.ediv_emod_unique'' (ne_of_gt hkk)).mpr
    refine ⟨?_,hc.2.2.1,?_⟩
    · have he := congrArg (fun a : Point m => a.z) hp
      change k*k*q.z+c.z+(∑j,(k*q.x j)*c.y j)=p.z at he
      unfold coarseCentralDividend
      simp_rw [fun j : Fin m => (hx j).1,fun j : Fin m => (hy j).2]
      omega
    · simpa only [abs_of_pos hkk] using hc.2.2.2
  constructor
  · apply Point.ext
    · funext j;exact (hx j).1
    · funext j;exact (hy j).1
    · exact hz.1
  · apply Point.ext
    · funext j;exact (hx j).2
    · funext j;exact (hy j).2
    · exact hz.2

 theorem exists_unique_coarse_left_cell {m : ℕ} {k : ℤ} (hk : 0<k) (p : Point m) :
    ∃!qc : Point m×Point m,IsCoarseRemainder k qc.2 ∧ integerDilate k qc.1*qc.2=p := by
  refine ⟨(coarseQuotient k p,coarseRemainder k p),
    ⟨coarseRemainder_isCoarse hk p,coarse_left_factorization k p⟩,?_⟩
  rintro ⟨q,c⟩ ⟨hc,hp⟩
  have hu := coarse_left_unique hk p q c hc hp
  exact Prod.ext hu.1.symm hu.2.symm

end
end RicciVerification.Lattice

#print axioms RicciVerification.Lattice.coarseCentralDividend
#print axioms RicciVerification.Lattice.coarseQuotient
#print axioms RicciVerification.Lattice.coarseRemainder
#print axioms RicciVerification.Lattice.IsCoarseRemainder
#print axioms RicciVerification.Lattice.coarse_left_factorization
#print axioms RicciVerification.Lattice.coarseRemainder_isCoarse
#print axioms RicciVerification.Lattice.coarse_left_unique
#print axioms RicciVerification.Lattice.exists_unique_coarse_left_cell
