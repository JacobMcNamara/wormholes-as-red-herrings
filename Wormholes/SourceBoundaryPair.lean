module

public import Wormholes.SourceBoundaryMaps

/-!
# Pairing two families of boundary identifications

The image of the combined family is the union of the two images.
Embedding the combined family requires disjointness across the two
families as well as an embedding of each family.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Set Wormholes.Spatial Wormholes.Spatial.Germ Outward

universe u v h v' u' z k w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X : sources.GermRep}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B D : Boundary.{w} Component}

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

theorem boundaryImage_join (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X) :
    boundaryImage (sliceFunctor := sliceFunctor) (B := B.sum D) (X := X)
      (ComponentMaps.join (componentGerm) a b) =
      boundaryImage a ∪ boundaryImage b := by
  ext x
  simp only [boundaryImage, mem_iUnion, mem_union]
  constructor
  · rintro ⟨i | j, h⟩
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr ⟨j,h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,h⟩

theorem embedded_join (a : BoundaryMaps sliceFunctor B X) (b : BoundaryMaps sliceFunctor D X) :
    Embedded (sliceFunctor := sliceFunctor) (B := B.sum D) (X := X) (ComponentMaps.join (componentGerm) a b) ↔
      Embedded a ∧ Embedded b ∧ Disjoint (boundaryImage a) (boundaryImage b) := by
  constructor
  · rintro ⟨hi,hd⟩
    refine ⟨⟨fun i => hi (.inl i),?_⟩,⟨fun j => hi (.inr j),?_⟩,?_⟩
    · intro i j h
      exact hd (i := .inl i) (j := .inl j) fun e => h (Sum.inl.inj e)
    · intro i j h
      exact hd (i := .inr i) (j := .inr j) fun e => h (Sum.inr.inj e)
    · apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hx'⟩ := mem_iUnion.mp hx
      obtain ⟨j,hy'⟩ := mem_iUnion.mp hy
      exact disjoint_left.mp (hd (i := .inl i) (j := .inr j) (by intro e; cases e)) hx' hy'
  · rintro ⟨ha,hb,hd⟩
    constructor
    · rintro (i | j)
      · exact ha.inj i
      · exact hb.inj j
    · rintro (i | i) (j | j) h
      · exact ha.disjoint (fun e => h (congrArg Sum.inl e))
      · exact hd.mono (boundaryImage_mem a i) (boundaryImage_mem b j)
      · exact hd.symm.mono (boundaryImage_mem b i) (boundaryImage_mem a j)
      · exact hb.disjoint (fun e => h (congrArg Sum.inr e))

end Wormholes.Source.SmoothStack.GermRep.Bordism
