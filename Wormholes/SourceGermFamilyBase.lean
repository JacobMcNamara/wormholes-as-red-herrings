module

public import Wormholes.SourceGermSide
public import Wormholes.SourceGermEmpty
public import Wormholes.SourceGermSum
public import Wormholes.SourceGermPoints
public import Mathlib.Data.Fintype.Option

/-!
# Disjoint union of the germs of spacetime at the boundary

To glue along B, first combine the germs of spacetime at its
components into one germ along their disjoint union. We retain
the past and future sides, so the conditions for gluing may be
checked on each component. The finite coproduct is constructed in
`SourceGermFamily`, including the case of the empty boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

/-- A compact subset with a specified past and future side.
The half-space conditions for a spatial 𝓧-manifold and connectedness
of an individual component are imposed in `Slice`. -/
structure CoorientedGermRep (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) where
  germRep : sources.GermRep
  compact : IsCompact germRep.carrier
  sides : Sides germRep.carrier

def CoorientedGermRep.reverse (s : CoorientedGermRep sources) : CoorientedGermRep sources :=
  ⟨s.germRep,s.compact,s.sides.reverse⟩

@[simp] theorem CoorientedGermRep.reverse_reverse (s : CoorientedGermRep sources) : s.reverse.reverse = s := rfl

def CoorientedGermRep.empty (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) :
    CoorientedGermRep sources where
  germRep := emptyGermRep sources
  compact := isCompact_empty
  sides := ⟨∅,∅,isOpen_empty,isOpen_empty,Set.empty_subset _,Set.empty_subset _,
    fun _ h => h.elim⟩

universe w
variable {ι κ : Type w}

/-- A choice of disjoint union of the given germs, with the
coproduct property for maps of germs and componentwise conditions
on the past and future sides. The choice lets us glue all the
components at once. -/
structure BoundaryUnion (D : ι → CoorientedGermRep sources) where
  apex : CoorientedGermRep sources
  leg : ∀ i, germOf (D i).germRep ⟶ germOf apex.germRep
  cover : ∀ x : apex.germRep.carrier, ∃ i y, point (leg i) y = x
  universal : ∀ {U : (shrink sources).Localization} (f : ∀ i, germOf (D i).germRep ⟶ U),
    ∃! m : germOf apex.germRep ⟶ U, ∀ i, leg i ≫ m = f i
  future : ∀ {T : sources.GermRep} (f : germOf apex.germRep ⟶ germOf T),
    OmitsSide f apex.sides.future ↔ ∀ i, OmitsSide (leg i ≫ f) (D i).sides.future
  past : ∀ {T : sources.GermRep} (f : germOf apex.germRep ⟶ germOf T),
    OmitsSide f apex.sides.past ↔ ∀ i, OmitsSide (leg i ≫ f) (D i).sides.past

namespace BoundaryUnion
variable {D : ι → CoorientedGermRep sources} (boundaryUnion : BoundaryUnion D) {U :
  (shrink sources).Localization}

theorem ext {f g : germOf boundaryUnion.apex.germRep ⟶ U}
    (h : ∀ i, boundaryUnion.leg i ≫ f = boundaryUnion.leg i ≫ g) : f = g :=
  (boundaryUnion.universal (fun i => boundaryUnion.leg i ≫ g)).unique h (fun _ => rfl)

def desc (f : ∀ i, germOf (D i).germRep ⟶ U) : germOf boundaryUnion.apex.germRep ⟶ U :=
  (boundaryUnion.universal f).choose

theorem leg_desc (f : ∀ i, germOf (D i).germRep ⟶ U) (i : ι) :
    boundaryUnion.leg i ≫ boundaryUnion.desc f = f i := (boundaryUnion.universal f).choose_spec.1 i

theorem omits_empty {a : germOf (emptyGermRep sources) ⟶ germOf T}
    (s : Set (emptyGermRep sources).ambient.base.space) : OmitsSide a s := by
  obtain ⟨D,r,hr,p,hp⟩ := representative a
  exact OmitsSide.of_eventually r hr p hp fun _ h => (r.valid h).elim

def ofEmpty (D : ι → CoorientedGermRep sources) [IsEmpty ι] : BoundaryUnion D where
  apex := CoorientedGermRep.empty sources
  leg i := isEmptyElim i
  cover x := x.property.elim
  universal {U} _ :=
    ⟨(emptyGermRepInitial sources).to U, fun i => isEmptyElim i,
      fun _ _ => (emptyGermRepInitial sources).hom_ext _ _⟩
  future _ := ⟨fun _ i => isEmptyElim i,fun _ => omits_empty _⟩
  past _ := ⟨fun _ i => isEmptyElim i,fun _ => omits_empty _⟩

end BoundaryUnion

end Wormholes.Source.SmoothStack.GermRep
