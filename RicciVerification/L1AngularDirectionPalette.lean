module

public import RicciVerification.L1AngularRunCharge
public import RicciVerification.LatticeBalancedWordBounds
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed finite actual lattice palette separates oriented vertical normals.

Author: lean_reuse_review Codex AI, exclusively authorized to author this
ONE new mathematical leaf. Earlier NY/CK, coefficient, finite-direction,
run-charge, axis and polygon strategy and supplier participation is
disclosed. The author is excluded from independent review of these bodies.
Focused cached-import native development evidence is recorded separately.

All four horizontal source coefficients are retained, in the literal
order (alpha_0,alpha_1,beta_0,beta_1). The dominant pivot is ANY k:Fin 4.
Its sign is unrestricted. L1 mass one yields an actual dominant absolute
coefficient at least 1/4. Pivot closeness at most 1/128 gives the child's
absolute pivot at least 31/128 and the SAME sign. Hence root ratios have
absolute value at most 4 and child ratios at most 5.

For ratio separation theta>0, choose M>=1 with M*theta>=16 BEFORE all
planes or cuts. A two-coordinate integral vector uses the other component
M and pivot component floor(-M*(rootRatio+childRatio)/2). An appropriate
OVERALL sign handles both ratio orders and both pivot signs. Every
integer component has absolute value at most 6M. No positive-axis
rotation or arbitrary lattice rotation is assumed.

The actual balancedStep, including its quadratic raw central correction,
doubles the horizontal projection. Therefore the selected direction
has child directionalValue>=1 and root directionalValue<=-1, actual
doubledSymmetricZ zero, and source word length at most 156M.
The ONE finite palette is the actual image of integerBox_2(6M) under
p |-> balancedStep(p.x,p.y), with identity removed. It is fixed before
every normalized coefficient pair, every pivot and every cut.
A final existence theorem chooses this palette and word bound from
theta alone.

Reuse: actual balanced integral subgroup, central-balance and 26r word
suppliers retain their separately credited primary/mathematical-review
source provenance. The authored L1AngularRunCharge directionalValue is
reused unchanged; this module supplies its previously unpaid geometric
signed-slope input. Canonical floor/cast/order APIs retain Mario Carneiro's
2018 and Kevin Kappelmann's Apache 2.0 notice in
Mathlib.Algebra.Order.Floor.{Defs,Ring}. Finite-sum/singleton and group
APIs retain Johannes Hölzl, Floris van Doorn, Sébastien Gouëzel, Alex J.
Best, Jeremy Avigad, Leonardo de Moura and original pinned contributors'
Apache 2.0 notices. No imported body or full proof ancestry is re-audited.

No coherent-model availability, stopping-region multiplicity, Carleson,
micro-scale or final NY conclusion is claimed here.
-/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option Elab.async false
open scoped BigOperators Pointwise
namespace RicciVerification.L1AngularDirectionPalette
noncomputable section
open RicciVerification.Lattice L1Perimeter L1AngularRunCharge
attribute [local instance] Classical.propDecidable

def coefficientVector (alpha beta : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![alpha 0,alpha 1,beta 0,beta 1]

def dotVector (a : Fin 4 → ℝ) (v : Fin 4 → ℤ) : ℝ :=
  ∑i,a i*(v i : ℝ)

theorem sum_four (a : Fin 4 → ℝ) :
    (∑i,a i)=a 0+a 1+a 2+a 3 := by
  norm_num [Fin.sum_univ_succ] <;> ring

theorem coefficientVector_mass (alpha beta : Fin 2 → ℝ) :
    (∑i,|coefficientVector alpha beta i|)=
      (∑j,|alpha j|)+(∑j,|beta j|) := by
  rw [sum_four]
  norm_num [coefficientVector,Fin.sum_univ_two] <;> ring

theorem unit_coefficient_abs_le_one (a : Fin 4 → ℝ)
    (ha : (∑i,|a i|)=1) (k : Fin 4) : |a k|≤1 := by
  calc
    _≤∑i,|a i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_univ k)
    _=1 := ha

theorem exists_dominant_coefficient (a : Fin 4 → ℝ)
    (ha : (∑i,|a i|)=1) : ∃k : Fin 4,(1/4 : ℝ)≤|a k| := by
  by_contra h
  push Not at h
  rw [sum_four] at ha
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  linarith only [ha,h0,h1,h2,h3]

theorem pivot_control {A B : ℝ}
    (hA : (1/4 : ℝ)≤|A|) (hclose : |B-A|≤1/128) :
    (31/128 : ℝ)≤|B| ∧ ((0<A ∧ 0<B) ∨ (A<0 ∧ B<0)) := by
  have htri := abs_sub_le A B 0
  simp only [sub_zero,abs_sub_comm A B] at htri
  have hB : (31/128 : ℝ)≤|B| := by linarith only [htri,hA,hclose]
  refine ⟨hB,?_⟩
  have hbounds := abs_le.mp hclose
  by_cases hp : 0<A
  · left
    refine ⟨hp,?_⟩
    rw [abs_of_pos hp] at hA
    linarith only [hA,hbounds.1]
  · right
    have hAneg : A<0 := by
      rw [abs_of_nonpos (le_of_not_gt hp)] at hA
      linarith only [hA]
    refine ⟨hAneg,?_⟩
    rw [abs_of_neg hAneg] at hA
    linarith only [hA,hbounds.2]

theorem root_ratio_bound (a : Fin 4 → ℝ) (ha : (∑i,|a i|)=1)
    (k : Fin 4) (hk : (1/4 : ℝ)≤|a k|) (j : Fin 4) :
    |a j/a k|≤4 := by
  have hp : 0 < |a k| := by linarith only [hk]
  rw [abs_div]
  apply (div_le_iff₀ hp).mpr
  have hj := unit_coefficient_abs_le_one a ha j
  nlinarith only [hj,hk]

theorem child_ratio_bound (b : Fin 4 → ℝ) (hb : (∑i,|b i|)=1)
    (k : Fin 4) (hk : (31/128 : ℝ)≤|b k|) (j : Fin 4) :
    |b j/b k|≤5 := by
  have hp : 0 < |b k| := by linarith only [hk]
  rw [abs_div]
  apply (div_le_iff₀ hp).mpr
  have hj := unit_coefficient_abs_le_one b hb j
  nlinarith only [hj,hk]

theorem dotVector_single (a : Fin 4 → ℝ) (k : Fin 4) (z : ℤ) :
    dotVector a (Pi.single k z)=a k*(z : ℝ) := by
  unfold dotVector
  calc
    _=a k*(((Pi.single k z : Fin 4 → ℤ) k) : ℝ) := by
      apply Finset.sum_eq_single k
      · intro i _ hi
        simp [Pi.single_apply,hi,Ne.symm hi]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    _=_ := by simp

theorem dotVector_add (a : Fin 4 → ℝ) (u v : Fin 4 → ℤ) :
    dotVector a (u+v)=dotVector a u+dotVector a v := by
  simp only [dotVector,Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem dotVector_neg_right (a : Fin 4 → ℝ) (v : Fin 4 → ℤ) :
    dotVector a (-v)= -dotVector a v := by
  simp only [dotVector,Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]

theorem dotVector_neg_left (a : Fin 4 → ℝ) (v : Fin 4 → ℤ) :
    dotVector (-a) v= -dotVector a v := by
  simp only [dotVector,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

def sparseVector (k j : Fin 4) (M : ℕ) (z : ℤ) : Fin 4 → ℤ :=
  Pi.single j (M : ℤ)+Pi.single k z

theorem dotVector_sparse (a : Fin 4 → ℝ) (k j : Fin 4) (M : ℕ) (z : ℤ) :
    dotVector a (sparseVector k j M z)=a j*(M : ℝ)+a k*(z : ℝ) := by
  simp only [sparseVector,dotVector_add,dotVector_single,Int.cast_natCast]

theorem sparse_pivot_formula (a : Fin 4 → ℝ) (k j : Fin 4) (M : ℕ) (z : ℤ)
    (hk : a k≠0) :
    dotVector a (sparseVector k j M z)=
      a k*((M : ℝ)*(a j/a k)+(z : ℝ)) := by
  rw [dotVector_sparse]
  field_simp [hk] <;> ring

theorem sparseVector_bound (k j : Fin 4) (hjk : j≠k) (M : ℕ) (z : ℤ)
    (hz : z.natAbs≤6*M) :
    ∀i,(sparseVector k j M z i).natAbs≤6*M := by
  intro i
  by_cases hi : i=j
  · subst i
    simp [sparseVector,Pi.single_apply,hjk,Ne.symm hjk] <;> omega
  · by_cases hk : i=k
    · subst i
      simpa [sparseVector,Pi.single_apply,hi,Ne.symm hi] using hz
    · simp [sparseVector,Pi.single_apply,hi,Ne.symm hi,hk,Ne.symm hk]

def midpointInteger (M : ℕ) (r s : ℝ) : ℤ :=
  ⌊-((M : ℝ)*(r+s))/2⌋

theorem midpointInteger_bound (M : ℕ) (hM : 1≤M) (r s : ℝ)
    (hr : |r|≤5) (hs : |s|≤5) :
    (midpointInteger M r s).natAbs≤6*M := by
  have hMr : (1 : ℝ)≤M := by exact_mod_cast hM
  have hm0 : (0 : ℝ)≤M := Nat.cast_nonneg M
  have hrb := abs_le.mp hr
  have hsb := abs_le.mp hs
  have hlo := Int.floor_le (-((M : ℝ)*(r+s))/2)
  have hhi := Int.lt_floor_add_one (-((M : ℝ)*(r+s))/2)
  have hsum : -10≤r+s ∧ r+s≤10 := by constructor <;> linarith only [hrb.1,hrb.2,hsb.1,hsb.2]
  have hl := mul_le_mul_of_nonneg_left hsum.1 hm0
  have hu := mul_le_mul_of_nonneg_left hsum.2 hm0
  have habs : |(midpointInteger M r s : ℝ)|≤6*(M : ℝ) := by
    unfold midpointInteger
    apply abs_le.mpr
    constructor <;> nlinarith only [hlo,hhi,hl,hu,hMr]
  have hc : ((midpointInteger M r s).natAbs : ℝ)≤((6*M : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,Nat.cast_mul,Nat.cast_ofNat]
    exact habs
  exact_mod_cast hc

theorem positive_gap_midpoint (M : ℕ) (hM : 1≤M)
    (theta A B r s : ℝ) (hscale : 16≤(M : ℝ)*theta)
    (hA : (1/8 : ℝ)≤A) (hB : (1/8 : ℝ)≤B)
    (hr : |r|≤5) (hs : |s|≤5) (hgap : theta≤s-r) :
    let z := midpointInteger M r s
    z.natAbs≤6*M ∧
      A*((M : ℝ)*r+(z : ℝ))≤-1/2 ∧
      1/2≤B*((M : ℝ)*s+(z : ℝ)) := by
  dsimp only
  have hz := midpointInteger_bound M hM r s hr hs
  have hdelta : 16≤(M : ℝ)*(s-r) :=
    hscale.trans (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg M))
  have hlo := Int.floor_le (-((M : ℝ)*(r+s))/2)
  have hhi := Int.lt_floor_add_one (-((M : ℝ)*(r+s))/2)
  have hroot : (M : ℝ)*r+(midpointInteger M r s : ℝ)≤-8 := by
    unfold midpointInteger
    nlinarith only [hdelta,hlo]
  have hchild : 7<(M : ℝ)*s+(midpointInteger M r s : ℝ) := by
    unfold midpointInteger
    nlinarith only [hdelta,hhi]
  have hrootMul := mul_le_mul_of_nonneg_left hroot (show 0≤A by linarith only [hA])
  have hchildMul := mul_le_mul_of_nonneg_left hchild.le (show 0≤B by linarith only [hB])
  exact ⟨hz,by nlinarith only [hrootMul,hA],by nlinarith only [hchildMul,hB]⟩

/-- Positive pivots, with both possible ratio orders and an explicit vector. -/
theorem positive_pivot_vector
    (M : ℕ) (hM : 1≤M) (theta : ℝ) (hscale : 16≤(M : ℝ)*theta)
    (a b : Fin 4 → ℝ) (k j : Fin 4) (hjk : j≠k)
    (hA : (1/8 : ℝ)≤a k) (hB : (1/8 : ℝ)≤b k)
    (hr : |a j/a k|≤5) (hs : |b j/b k|≤5)
    (hsep : theta≤|b j/b k-a j/a k|) :
    ∃v : Fin 4 → ℤ,(∀i,(v i).natAbs≤6*M) ∧
      dotVector a v≤-1/2 ∧ 1/2≤dotVector b v := by
  have hAn : a k≠0 := by linarith only [hA]
  have hBn : b k≠0 := by linarith only [hB]
  by_cases horder : a j/a k≤b j/b k
  · have hgap : theta≤b j/b k-a j/a k := by
      rwa [abs_of_nonneg (sub_nonneg.mpr horder)] at hsep
    obtain ⟨hz,ha,hb⟩ := positive_gap_midpoint M hM theta (a k) (b k)
      (a j/a k) (b j/b k) hscale hA hB hr hs hgap
    refine ⟨sparseVector k j M (midpointInteger M (a j/a k) (b j/b k)),
      sparseVector_bound k j hjk M _ hz,?_,?_⟩
    · rw [sparse_pivot_formula a k j M _ hAn]
      exact ha
    · rw [sparse_pivot_formula b k j M _ hBn]
      exact hb
  · have hgap : theta≤a j/a k-b j/b k := by
      rw [abs_of_nonpos (by linarith only [lt_of_not_ge horder])] at hsep
      linarith only [hsep]
    obtain ⟨hz,hb,ha⟩ := positive_gap_midpoint M hM theta (b k) (a k)
      (b j/b k) (a j/a k) hscale hB hA hs hr hgap
    let v := sparseVector k j M (midpointInteger M (b j/b k) (a j/a k))
    have hv := sparseVector_bound k j hjk M _ hz
    refine ⟨-v,?_,?_,?_⟩
    · intro i
      simpa only [Pi.neg_apply,Int.natAbs_neg] using hv i
    · rw [dotVector_neg_right]
      have h := sparse_pivot_formula a k j M (midpointInteger M (b j/b k) (a j/a k)) hAn
      change dotVector a v=a k*((M : ℝ)*(a j/a k)+_) at h
      rw [h]
      nlinarith only [ha]
    · rw [dotVector_neg_right]
      have h := sparse_pivot_formula b k j M (midpointInteger M (b j/b k) (a j/a k)) hBn
      change dotVector b v=b k*((M : ℝ)*(b j/b k)+_) at h
      rw [h]
      nlinarith only [hb]


/-- Both pivot signs; the only sign change is in the actual integer vector. -/
theorem opposed_integer_vector
    (M : ℕ) (hM : 1≤M) (theta : ℝ) (htheta : 0<theta)
    (hscale : 16≤(M : ℝ)*theta)
    (a b : Fin 4 → ℝ) (ha : (∑i,|a i|)=1) (hb : (∑i,|b i|)=1)
    (k j : Fin 4) (hk : (1/4 : ℝ)≤|a k|)
    (hclose : |b k-a k|≤1/128)
    (hsep : theta≤|b j/b k-a j/a k|) :
    ∃v : Fin 4 → ℤ,(∀i,(v i).natAbs≤6*M) ∧
      dotVector a v≤-1/2 ∧ 1/2≤dotVector b v := by
  obtain ⟨hBk,hsign⟩ := pivot_control hk hclose
  have hAn : a k≠0 := abs_pos.mp (by linarith only [hk])
  have hBn : b k≠0 := abs_pos.mp (by linarith only [hBk])
  have hjk : j≠k := by
    intro he
    rw [he,div_self hBn,div_self hAn,sub_self,abs_zero] at hsep
    linarith only [hsep,htheta]
  have har : |a j/a k|≤5 := (root_ratio_bound a ha k hk j).trans (by norm_num)
  have hbr : |b j/b k|≤5 := child_ratio_bound b hb k hBk j
  rcases hsign with ⟨hAp,hBp⟩|⟨hAm,hBm⟩
  · have hA : (1/8 : ℝ)≤a k := by
      rw [abs_of_pos hAp] at hk
      linarith only [hk]
    have hB : (1/8 : ℝ)≤b k := by
      rw [abs_of_pos hBp] at hBk
      linarith only [hBk]
    exact positive_pivot_vector M hM theta hscale a b k j hjk hA hB har hbr hsep
  · have hA : (1/8 : ℝ)≤(-a) k := by
      rw [abs_of_neg hAm] at hk
      change (1/8 : ℝ)≤ -(a k)
      linarith only [hk]
    have hB : (1/8 : ℝ)≤(-b) k := by
      rw [abs_of_neg hBm] at hBk
      change (1/8 : ℝ)≤ -(b k)
      linarith only [hBk]
    have har' : |(-a) j/(-a) k|≤5 := by
      simpa only [Pi.neg_apply,neg_div_neg_eq] using har
    have hbr' : |(-b) j/(-b) k|≤5 := by
      simpa only [Pi.neg_apply,neg_div_neg_eq] using hbr
    have hsep' : theta≤|(-b) j/(-b) k-(-a) j/(-a) k| := by
      simpa only [Pi.neg_apply,neg_div_neg_eq] using hsep
    obtain ⟨v,hv,hroot,hchild⟩ := positive_pivot_vector M hM theta hscale
      (-a) (-b) k j hjk hA hB har' hbr' hsep'
    refine ⟨-v,?_,?_,?_⟩
    · intro i
      simpa only [Pi.neg_apply,Int.natAbs_neg] using hv i
    · simpa only [dotVector_neg_right,dotVector_neg_left] using hroot
    · simpa only [dotVector_neg_right,dotVector_neg_left] using hchild

def vectorCarrier (v : Fin 4 → ℤ) : Point 2 :=
  ⟨![v 0,v 1],![v 2,v 3],0⟩

def integerDirection (v : Fin 4 → ℤ) : Point 2 :=
  balancedStep (vectorCarrier v).x (vectorCarrier v).y

def sourceDirectional (a : Fin 4 → ℝ) (g : Point 2) : ℝ :=
  directionalValue ![a 0,a 1] ![a 2,a 3] g

theorem sourceDirectional_integerDirection (a : Fin 4 → ℝ) (v : Fin 4 → ℤ) :
    sourceDirectional a (integerDirection v)=2*dotVector a v := by
  rw [dotVector,sum_four]
  norm_num [sourceDirectional,directionalValue,integerDirection,vectorCarrier,
    balancedStep,balancedOrbitPoint,Fin.sum_univ_two] <;> ring

theorem sourceDirectional_coefficientVector (alpha beta : Fin 2 → ℝ) (g : Point 2) :
    sourceDirectional (coefficientVector alpha beta) g=directionalValue alpha beta g := by
  simp [sourceDirectional,coefficientVector,directionalValue,Fin.sum_univ_two]

theorem sourceDirectional_one (a : Fin 4 → ℝ) :
    sourceDirectional a (1 : Point 2)=0 := by
  simp [sourceDirectional,directionalValue]

/-- One literal finite palette, independent of every plane and cut. -/
def directionPalette (M : ℕ) : Finset (Point 2) :=
  ((integerBox 2 (6*M)).image (fun p => balancedStep p.x p.y)).erase 1

theorem directionPalette_spec (M : ℕ) (hM : 1≤M)
    (g : Point 2) (hg : g∈directionPalette M) :
    (g.x≠0 ∨ g.y≠0) ∧ doubledSymmetricZ g=0 ∧ g∈wordBall 2 (156*M) := by
  obtain ⟨hne,himage⟩ := Finset.mem_erase.mp hg
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp himage
  have hxy : p.x≠0 ∨ p.y≠0 := by
    by_contra h
    push Not at h
    apply hne
    ext j <;> simp [balancedStep,balancedOrbitPoint,h.1,h.2]
  have hbounds := (mem_integerBox p).mp hp
  have hu (j : Fin 2) : (p.x j).natAbs≤6*M := by
    have hc : ((p.x j).natAbs : ℤ)≤((6*M : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs] using hbounds.1 j
    exact_mod_cast hc
  have hv (j : Fin 2) : (p.y j).natAbs≤6*M := by
    have hc : ((p.y j).natAbs : ℤ)≤((6*M : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs] using hbounds.2.1 j
    exact_mod_cast hc
  refine ⟨balancedStep_projection_nonzero p.x p.y hxy,?_,?_⟩
  · exact doubledSymmetricZ_balanced p.x p.y 1
  · have hw := balancedStep_mem_wordBall p.x p.y (show 1≤6*M by omega) hu hv
    simpa only [show 26*(6*M)=156*M by ring] using hw

theorem integerDirection_mem_palette (M : ℕ) (v : Fin 4 → ℤ)
    (hv : ∀i,(v i).natAbs≤6*M) (hne : integerDirection v≠1) :
    integerDirection v∈directionPalette M := by
  have hc (i : Fin 4) : |v i|≤((6*M : ℕ) : ℤ) := by
    have hi : ((v i).natAbs : ℤ)≤((6*M : ℕ) : ℤ) := by exact_mod_cast hv i
    simpa only [Int.natCast_natAbs] using hi
  have hp : vectorCarrier v∈integerBox 2 (6*M) := by
    apply (mem_integerBox (vectorCarrier v)).mpr
    refine ⟨?_,?_,?_⟩
    · intro i
      fin_cases i
      · simpa [vectorCarrier] using hc 0
      · simpa [vectorCarrier] using hc 1
    · intro i
      fin_cases i
      · simpa [vectorCarrier] using hc 2
      · simpa [vectorCarrier] using hc 3
    · simp [vectorCarrier]
  exact Finset.mem_erase.mpr ⟨hne,Finset.mem_image.mpr ⟨vectorCarrier v,hp,rfl⟩⟩

/-- Any dominant pivot sign and any separated other pivot ratio produce
a genuine member of the same fixed finite source palette. -/
theorem exists_opposed_palette_direction
    (M : ℕ) (hM : 1≤M) (theta : ℝ) (htheta : 0<theta)
    (hscale : 16≤(M : ℝ)*theta)
    (a b : Fin 4 → ℝ) (ha : (∑i,|a i|)=1) (hb : (∑i,|b i|)=1)
    (k j : Fin 4) (hk : (1/4 : ℝ)≤|a k|)
    (hclose : |b k-a k|≤1/128)
    (hsep : theta≤|b j/b k-a j/a k|) :
    ∃g∈directionPalette M,
      1≤sourceDirectional b g ∧ sourceDirectional a g≤-1 ∧
      doubledSymmetricZ g=0 ∧ g∈wordBall 2 (156*M) := by
  obtain ⟨v,hv,hroot,hchild⟩ :=
    opposed_integer_vector M hM theta htheta hscale a b ha hb k j hk hclose hsep
  let g := integerDirection v
  have hpos : 1≤sourceDirectional b g := by
    change 1≤sourceDirectional b (integerDirection v)
    rw [sourceDirectional_integerDirection]
    linarith only [hchild]
  have hneg : sourceDirectional a g≤-1 := by
    change sourceDirectional a (integerDirection v)≤-1
    rw [sourceDirectional_integerDirection]
    linarith only [hroot]
  have hne : g≠1 := by
    intro h
    rw [h,sourceDirectional_one] at hpos
    norm_num at hpos
  have hg := integerDirection_mem_palette M v hv hne
  have hspec := directionPalette_spec M hM g hg
  exact ⟨g,hg,hpos,hneg,hspec.2.1,hspec.2.2⟩

/-- The literal alpha/beta interface consumed by AngularRunCharge. -/
theorem exists_opposed_source_direction
    (M : ℕ) (hM : 1≤M) (theta : ℝ) (htheta : 0<theta)
    (hscale : 16≤(M : ℝ)*theta)
    (alpha beta alphaC betaC : Fin 2 → ℝ)
    (hroot : (∑j,|alpha j|)+(∑j,|beta j|)=1)
    (hchild : (∑j,|alphaC j|)+(∑j,|betaC j|)=1)
    (k j : Fin 4) (hk : (1/4 : ℝ)≤|coefficientVector alpha beta k|)
    (hclose : |coefficientVector alphaC betaC k-coefficientVector alpha beta k|≤1/128)
    (hsep : theta≤|coefficientVector alphaC betaC j/coefficientVector alphaC betaC k-
      coefficientVector alpha beta j/coefficientVector alpha beta k|) :
    ∃g∈directionPalette M,
      1≤directionalValue alphaC betaC g ∧ directionalValue alpha beta g≤-1 ∧
      doubledSymmetricZ g=0 ∧ g∈wordBall 2 (156*M) := by
  have hr : (∑i,|coefficientVector alpha beta i|)=1 := by
    rw [coefficientVector_mass,hroot]
  have hc : (∑i,|coefficientVector alphaC betaC i|)=1 := by
    rw [coefficientVector_mass,hchild]
  obtain ⟨g,hg,hp,hn,hz,hw⟩ := exists_opposed_palette_direction M hM theta htheta hscale
    (coefficientVector alpha beta) (coefficientVector alphaC betaC) hr hc k j hk hclose hsep
  exact ⟨g,hg,by simpa only [sourceDirectional_coefficientVector] using hp,
    by simpa only [sourceDirectional_coefficientVector] using hn,hz,hw⟩

/-- Palette and actual source word budget are chosen from theta alone,
before ALL normalized plane coefficients, pivot indices or cuts. -/
theorem exists_fixed_opposed_palette (theta : ℝ) (htheta : 0<theta) :
    ∃(D : Finset (Point 2))(d : ℕ),1≤d ∧
      (∀g∈D,(g.x≠0 ∨ g.y≠0) ∧ doubledSymmetricZ g=0 ∧ g∈wordBall 2 d) ∧
      ∀(a b : Fin 4 → ℝ),(∑i,|a i|)=1 → (∑i,|b i|)=1 →
        ∀(k j : Fin 4),(1/4 : ℝ)≤|a k| → |b k-a k|≤1/128 →
          theta≤|b j/b k-a j/a k| →
            ∃g∈D,1≤sourceDirectional b g ∧ sourceDirectional a g≤-1 := by
  obtain ⟨M,hMt⟩ := exists_nat_gt (16/theta)
  have hM0 : (0 : ℝ)<M := (div_pos (by norm_num : (0 : ℝ)<16) htheta).trans hMt
  have hMn : 0<M := by exact_mod_cast hM0
  have hM : 1≤M := by omega
  have hscale : 16≤(M : ℝ)*theta := ((div_lt_iff₀ htheta).mp hMt).le
  refine ⟨directionPalette M,156*M,by omega,directionPalette_spec M hM,?_⟩
  intro a b ha hb k j hk hclose hsep
  obtain ⟨g,hg,hp,hn,_hz,_hw⟩ :=
    exists_opposed_palette_direction M hM theta htheta hscale a b ha hb k j hk hclose hsep
  exact ⟨g,hg,hp,hn⟩

end
end RicciVerification.L1AngularDirectionPalette
end

#print axioms RicciVerification.L1AngularDirectionPalette.coefficientVector
#print axioms RicciVerification.L1AngularDirectionPalette.dotVector
#print axioms RicciVerification.L1AngularDirectionPalette.sum_four
#print axioms RicciVerification.L1AngularDirectionPalette.coefficientVector_mass
#print axioms RicciVerification.L1AngularDirectionPalette.unit_coefficient_abs_le_one
#print axioms RicciVerification.L1AngularDirectionPalette.exists_dominant_coefficient
#print axioms RicciVerification.L1AngularDirectionPalette.pivot_control
#print axioms RicciVerification.L1AngularDirectionPalette.root_ratio_bound
#print axioms RicciVerification.L1AngularDirectionPalette.child_ratio_bound
#print axioms RicciVerification.L1AngularDirectionPalette.dotVector_single
#print axioms RicciVerification.L1AngularDirectionPalette.dotVector_add
#print axioms RicciVerification.L1AngularDirectionPalette.dotVector_neg_right
#print axioms RicciVerification.L1AngularDirectionPalette.dotVector_neg_left
#print axioms RicciVerification.L1AngularDirectionPalette.sparseVector
#print axioms RicciVerification.L1AngularDirectionPalette.dotVector_sparse
#print axioms RicciVerification.L1AngularDirectionPalette.sparse_pivot_formula
#print axioms RicciVerification.L1AngularDirectionPalette.sparseVector_bound
#print axioms RicciVerification.L1AngularDirectionPalette.midpointInteger
#print axioms RicciVerification.L1AngularDirectionPalette.midpointInteger_bound
#print axioms RicciVerification.L1AngularDirectionPalette.positive_gap_midpoint
#print axioms RicciVerification.L1AngularDirectionPalette.positive_pivot_vector
#print axioms RicciVerification.L1AngularDirectionPalette.opposed_integer_vector
#print axioms RicciVerification.L1AngularDirectionPalette.vectorCarrier
#print axioms RicciVerification.L1AngularDirectionPalette.integerDirection
#print axioms RicciVerification.L1AngularDirectionPalette.sourceDirectional
#print axioms RicciVerification.L1AngularDirectionPalette.sourceDirectional_integerDirection
#print axioms RicciVerification.L1AngularDirectionPalette.sourceDirectional_coefficientVector
#print axioms RicciVerification.L1AngularDirectionPalette.sourceDirectional_one
#print axioms RicciVerification.L1AngularDirectionPalette.directionPalette
#print axioms RicciVerification.L1AngularDirectionPalette.directionPalette_spec
#print axioms RicciVerification.L1AngularDirectionPalette.integerDirection_mem_palette
#print axioms RicciVerification.L1AngularDirectionPalette.exists_opposed_palette_direction
#print axioms RicciVerification.L1AngularDirectionPalette.exists_opposed_source_direction
#print axioms RicciVerification.L1AngularDirectionPalette.exists_fixed_opposed_palette
