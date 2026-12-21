module

public import Wormholes.GermSpacetimeJoin
public import Wormholes.GermGluingStructureInChart
public import Wormholes.GermGluingBoundaryCharts

/-!
# The 𝓧-structure on the glued manifold

The two maps of germs from the common boundary identify the
restrictions of the 𝓧-structures. For this sheaf of sets there
is a unique germ of 𝓧-structure on the union in a fixed gluing
chart. The remaining boundary inherits the local model.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime.Join

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
variable {X Y Z : Spacetime.{u} smoothModel} {S K : Set X.space} {T L : Set Y.space} {p : Map S T}
variable {sheaves : StructureSheaves.{_,u,w} (spaces smoothModel)} {action : Action (rule smoothModel) sheaves}
  {x : SectionGerm (sheaves X) K} {y : SectionGerm (sheaves Y) L} {d : SectionGerm (sheaves X) S}
  {hK : IsCompact K} {hL : IsCompact L} {hs : IsCompact S} {ht : IsCompact T}
  {s : Sides S} {t : Sides T}
open StructuredRegion
variable (q : Join p K L)


theorem regular {D : Set ModelSpace} (hK : IsCompact K) (hL : IsCompact L)
    (ho : s.Outgoing K) (hi : t.Incoming L) (hc : p.Carries s t)
    (bk : BoundaryModel smoothModel D K) (bl : BoundaryModel smoothModel D L) :
    BoundaryModel smoothModel D q.chart.support :=
  q.chart.boundaryModel q.fl q.il q.fr q.ir hK hL ho.subset hi.subset (hc.fill ho hi) bk bl

def leftLeg (hK : IsCompact K) (hL : IsCompact L) :
    Region.piece (rule smoothModel) K hK ⟶ Region.piece (rule smoothModel) q.chart.support (q.chart.compact
      hK hL) :=
  q.chart.leftLeg (X := spaces smoothModel) (i := X) (j := Y) (k := q.ambient) hK hL q.fl q.il

def rightLeg (hK : IsCompact K) (hL : IsCompact L) :
    Region.piece (rule smoothModel) L hL ⟶ Region.piece (rule smoothModel) q.chart.support (q.chart.compact
      hK hL) :=
  q.chart.rightLeg (X := spaces smoothModel) (i := X) (j := Y) (k := q.ambient) hK hL q.fr q.ir

/-- A specific germ of an 𝓧-structure exhibits the pushout with the given coordinate maps. -/
def Glued (a : piece action hs d ⟶ piece action hK x) (b : piece action hs d ⟶ piece action hL y)
    (z : SectionGerm (sheaves q.ambient) q.chart.support) : Prop :=
  ∃ (m : piece action hK x ⟶ piece action (q.chart.compact hK hL) z)
    (n : piece action hL y ⟶ piece action (q.chart.compact hK hL) z),
    m.val = q.leftLeg hK hL ∧ n.val = q.rightLeg hK hL ∧ IsPushout a b m n

theorem glue (hp : p.Smooth smoothModel smoothModel) (hS : S ⊆ K) (hT : T ⊆ L)
    (a : piece action hs d ⟶ piece action hK x) (b : piece action hs d ⟶ piece action hL y)
    (ha : a.val = Region.incl hS)
    (hb : b.val = (Region.ofEtale (A := Region.piece (rule smoothModel) S hs)
      (B := Region.piece (rule smoothModel) T ht) p hp).hom ≫ Region.incl hT) :
    ∃! z : SectionGerm (sheaves q.ambient) q.chart.support, q.Glued a b z :=
  q.chart.transport_glue (X := spaces smoothModel) (i := X) (j := Y) (k := q.ambient)
    hp q.fl q.il q.fr q.ir hS hT hK hL hs ht a b ha hb

end Wormholes.Spatial.Germ.Spacetime.Join
