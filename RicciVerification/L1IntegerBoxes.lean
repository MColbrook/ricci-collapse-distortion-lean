module

public import RicciVerification.L1GlobalCutCounting
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Genuine finite coordinate boxes in the source asymmetric Heisenberg
coordinates. Exact membership/cardinality and actual word reachability
are proved from concrete finite encodings. These boxes are a discrete
supplier for finite-perimeter regularization, not a corona hypothesis. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Finset
open scoped Pointwise symmDiff BigOperators
namespace RicciVerification.L1Perimeter
noncomputable section
open RicciVerification.Lattice

def signedBoxPoint {m r : ℕ} (b : UpperBox m r) : Point m :=
  ⟨(fun i => ((b.1 i : ℕ) : ℤ)-r),(fun i => ((b.2.1 i : ℕ) : ℤ)-r),
    ((b.2.2 : ℕ) : ℤ)-r^2⟩

lemma signedBoxPoint_injective (m r : ℕ) : Function.Injective (@signedBoxPoint m r) := by
  intro b c he
  apply Prod.ext
  · funext i
    apply Fin.ext
    have h := congrArg (fun q : Point m => q.x i) he
    dsimp [signedBoxPoint] at h
    omega
  · apply Prod.ext
    · funext i
      apply Fin.ext
      have h := congrArg (fun q : Point m => q.y i) he
      dsimp [signedBoxPoint] at h
      omega
    · apply Fin.ext
      have h := congrArg Point.z he
      dsimp [signedBoxPoint] at h
      omega

lemma signedIndex_decode {M : ℕ} (a : ℤ) (ha : |a| ≤ (M : ℤ)) :
    (((signedIndex a ha : Fin (2*M+1)) : ℕ) : ℤ)-M=a := by
  have hh := abs_le.mp ha
  dsimp [signedIndex]
  omega

def integerBox (m r : ℕ) : Finset (Point m) := Finset.univ.image (@signedBoxPoint m r)

/-- Exact source coordinate bounds for the actual finite integer box,
including the degenerate radius-zero box. -/
theorem mem_integerBox {m r : ℕ} (q : Point m) : q ∈ integerBox m r ↔
    (∀ i, |q.x i| ≤ (r : ℤ)) ∧ (∀ i, |q.y i| ≤ (r : ℤ)) ∧ |q.z| ≤ (r : ℤ)^2 := by
  constructor
  · intro hq
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    refine ⟨?_,?_,?_⟩
    · intro i
      have hi := (b.1 i).isLt
      change |((b.1 i : ℕ) : ℤ)-r| ≤ _
      rw [abs_le]
      constructor <;> omega
    · intro i
      have hi := (b.2.1 i).isLt
      change |((b.2.1 i : ℕ) : ℤ)-r| ≤ _
      rw [abs_le]
      constructor <;> omega
    · have hi := b.2.2.isLt
      change |((b.2.2 : ℕ) : ℤ)-(r : ℤ)^2| ≤ _
      have hr : ((r^2 : ℕ) : ℤ)=(r : ℤ)^2 := by norm_cast
      rw [abs_le]
      constructor <;> omega
  · rintro ⟨hx,hy,hz⟩
    have hz' : |q.z| ≤ ((r^2 : ℕ) : ℤ) := by exact_mod_cast hz
    let b : UpperBox m r := ((fun i => signedIndex (q.x i) (hx i)),
      (fun i => signedIndex (q.y i) (hy i)),signedIndex q.z hz')
    apply Finset.mem_image.mpr
    refine ⟨b,Finset.mem_univ _,?_⟩
    apply Point.ext
    · funext i
      exact signedIndex_decode (q.x i) (hx i)
    · funext i
      exact signedIndex_decode (q.y i) (hy i)
    · change (((signedIndex q.z hz' : Fin (2*r^2+1)) : ℕ) : ℤ)-(r : ℤ)^2=q.z
      simpa only [Nat.cast_pow] using signedIndex_decode q.z hz'

/-- Exact actual cardinality, with the homogeneous horizontal/central
radii of the source Heisenberg coordinate boxes. -/
theorem integerBox_card (m r : ℕ) :
    (integerBox m r).card=(2*r+1)^(2*m)*(2*r^2+1) := by
  rw [integerBox,Finset.card_image_of_injective _ (signedBoxPoint_injective m r),Finset.card_univ]
  simpa only [Nat.card_eq_fintype_card] using upperBox_card m r

/-- Every actual H5 box point is reached by the source generators within
radius14r, for every positive integer r; no metric comparability is assumed. -/
theorem integerBox_mem_wordBall {r : ℕ} (hr : 1 ≤ r) {q : Point 2}
    (hq : q ∈ integerBox 2 r) : q ∈ wordBall 2 (14*r) := by
  obtain ⟨hx,hy,hz⟩ := (mem_integerBox q).mp hq
  have hx' (i : Fin 2) : (q.x i).natAbs ≤ r := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using hx i
  have hy' (i : Fin 2) : (q.y i).natAbs ≤ r := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using hy i
  have hz' : q.z.natAbs ≤ r^2 := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs,Nat.cast_pow] using hz
  exact wordBall_mono (by omega) (coordinate_box_mem_wordBall (0 : Fin 2) r q hx' hy' hz')

#print axioms signedBoxPoint_injective
#print axioms mem_integerBox
#print axioms integerBox_card
#print axioms integerBox_mem_wordBall

end
end RicciVerification.L1Perimeter
