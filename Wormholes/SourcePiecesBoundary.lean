module

public import Wormholes.SourcePiecesSum
public import Wormholes.SourceGermRemainingBoundarySides
public import Wormholes.SourceGermFrontier

/-!
# The topology of a finite union along each component

The other components have compact image disjoint from the chosen one.
This permits both reflection of interior and postcomposition of
boundary identifications with coproduct injections.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W D B : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

open Set
universe w
variable {ι κ : Type w} {F : ι → sources.GermRep}

namespace Pieces
variable (q : Pieces F) {i j : ι}

theorem disjoint (hne : i ≠ j) : Disjoint (spatialImage (q.leg i)) (spatialImage (q.leg j)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  exact hne (q.index x y (Subtype.ext e.symm))

theorem subset (a : germOf S ⟶ germOf (F i)) : spatialImage (a ≫ q.leg i) ⊆ spatialImage (q.leg i) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨point a x,congrArg Subtype.val (point_comp _ _ _).symm⟩

theorem inj_comp {a : germOf S ⟶ germOf (F i)} (h : Function.Injective (point a)) :
    Function.Injective (point (a ≫ q.leg i)) := by
  intro x y e
  rw [point_comp,point_comp] at e
  exact h (q.inj i e)

variable [Finite ι]

theorem complement (i : ι) :
    ∃ (Y : sources.GermRep) (r : germOf Y ⟶ germOf q.apex), IsCompact Y.carrier ∧
      Disjoint (spatialImage (q.leg i)) (spatialImage r) ∧
      ∀ x : q.apex.carrier, (∃ y, point (q.leg i) y = x) ∨ (∃ z, point r z = x) := by
  let K := ⋃ j : {j // j ≠ i}, spatialImage (q.leg j.val)
  have hk : IsCompact K := isCompact_iUnion fun j => spatialImage_compact (q.compact_piece j.val) _
  have hu : K ⊆ q.apex.carrier := by
    intro x hx
    obtain ⟨j,y,rfl⟩ := mem_iUnion.mp hx
    exact (point (q.leg j.val) y).property
  refine ⟨_,sub q.apex.ambient hu,hk,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ hx ⟨y,rfl⟩
    dsimp only at hx
    erw [point_sub] at hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp y.property
    exact disjoint_left.mp (q.disjoint j.property.symm) hx hj
  · intro x
    obtain ⟨j,y,rfl⟩ := q.cover x
    by_cases e : j = i
    · subst j
      exact Or.inl ⟨y,rfl⟩
    · have h : (point (q.leg j) y).val ∈ K := mem_iUnion.mpr ⟨⟨j,e⟩,y,rfl⟩
      exact Or.inr ⟨⟨_,h⟩,Subtype.ext (point_sub _ _)⟩

theorem omits {a : germOf S ⟶ germOf (F i)} {s : Set S.ambient.base.space} (ha : OmitsSide a s) :
    OmitsSide (a ≫ q.leg i) s := by
  obtain ⟨Y,r,hY,hD,hc⟩ := q.complement i
  exact ha.post (q.compact_piece i) hY (q.inj i) hc (hD.mono_left (q.subset a))

theorem frontier_iff (x : (F i).carrier) :
    (point (q.leg i) x).val ∈ frontier q.apex.carrier ↔ x.val ∈ frontier (F i).carrier := by
  obtain ⟨Y,r,hY,hD,hc⟩ := q.complement i
  rw [mem_frontier_iff_notMem_interior (point (q.leg i) x).property,
    mem_frontier_iff_notMem_interior x.property]
  exact not_congr ⟨reflects_interior (q.compact_piece i) hY (q.inj i) hc x
    (disjoint_left.mp hD ⟨x,rfl⟩),point_interior _ _⟩

end Pieces
end Wormholes.Source.SmoothStack.GermRep
