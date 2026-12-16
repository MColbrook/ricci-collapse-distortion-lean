module

public import RicciVerification.GrushinFinitePolygon

/-! Bundle finite polygon certificates without introducing geometric assumptions.
Concrete source-core stages below supply every simplicity, delta-move and
subdivision proof. Canonical finite move equivalence then supplies the actual
bilipschitz homeomorphism. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace RicciVerification.Grushin.Wu
open TauCeti

/-- The canonical simple polygon with exactly the certified underlying data. -/
def bundleSimplePolygon {n : ℕ} [NeZero n] (p : Polygon ThreeSpace n)
    (hp : p.IsSimple ℝ) : SimplePolygon ℝ ThreeSpace where
  numVertices := n
  toPolygon := p
  isSimple := hp

/-- A certified actual insertion gives a genuine canonical elementary move. -/
theorem bundle_delta_equivalent {n : ℕ} [NeZero n]
    {p : Polygon ThreeSpace n} {q : Polygon ThreeSpace (n+1)}
    (hp : p.IsSimple ℝ) (hq : q.IsSimple ℝ) (i : Fin n) (c : ThreeSpace)
    (h : p.IsDeltaMove ℝ i c) (he : p.insertVertex i c=q) :
    SimplePolygon.CombinatoriallyEquivalent (bundleSimplePolygon p hp) (bundleSimplePolygon q hq) := by
  cases he
  exact (SimplePolygon.IsElementaryMove.deltaMove (bundleSimplePolygon p hp) i c h).combinatoriallyEquivalent

/-- A certified strict subdivision gives a canonical elementary move as well. -/
theorem bundle_subdivision_equivalent {n : ℕ} [NeZero n]
    {p : Polygon ThreeSpace n} {q : Polygon ThreeSpace (n+1)}
    (hp : p.IsSimple ℝ) (hq : q.IsSimple ℝ) (i : Fin n) (c : ThreeSpace)
    (hc : c∈p.edgeSet ℝ i) (he : p.insertVertex i c=q) :
    SimplePolygon.CombinatoriallyEquivalent (bundleSimplePolygon p hp) (bundleSimplePolygon q hq) := by
  cases he
  exact (SimplePolygon.IsElementaryMove.subdivide (bundleSimplePolygon p hp) i c hc hq).combinatoriallyEquivalent

end RicciVerification.Grushin.Wu
end
