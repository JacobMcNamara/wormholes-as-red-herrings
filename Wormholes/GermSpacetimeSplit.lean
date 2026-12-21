module

public import Wormholes.GermSpacetimeBoundaryIdentifications

/-!
# Separating two families of boundary components

The image of the combined family is the union of the images.
The disjointness conditions between the two families amount
to disjointness of these images, also for empty families.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Set CategoryTheory StructuredRegion Outward

universe u v h w z

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {A B : Boundary.{z} N} {U : StructuredRegion action}

theorem componentImages_join (a : ComponentMaps Φ A U) (b : ComponentMaps Φ B U) :
    componentImages (Outward.ComponentMaps.join Φ a b) = componentImages a ∪ componentImages b := by
  ext x
  simp only [componentImages,mem_iUnion,mem_union]
  constructor
  · rintro ⟨i | j,h⟩
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr ⟨j,h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,h⟩

theorem embedded_join (a : ComponentMaps Φ A U) (b : ComponentMaps Φ B U) :
    Embedded (Outward.ComponentMaps.join Φ a b) ↔
      Embedded a ∧ Embedded b ∧ Disjoint (componentImages a) (componentImages b) := by
  constructor
  · rintro ⟨hinj,hdis⟩
    refine ⟨⟨fun i => hinj (.inl i),?_⟩,⟨fun j => hinj (.inr j),?_⟩,?_⟩
    · intro i j h
      exact hdis (i := .inl i) (j := .inl j) (fun he => h (Sum.inl.inj he))
    · intro i j h
      exact hdis (i := .inr i) (j := .inr j) (fun he => h (Sum.inr.inj he))
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact Set.disjoint_left.mp (hdis (i := .inl i) (j := .inr j) (by intro h; cases h)) hi hj
  · rintro ⟨ha,hb,hd⟩
    constructor
    · rintro (i | j)
      · exact ha.1 i
      · exact hb.1 j
    · rintro (i | i) (j | j) h
      · exact ha.2 (fun e => h (congrArg Sum.inl e))
      · exact hd.mono (image_componentImages a i) (image_componentImages b j)
      · exact hd.symm.mono (image_componentImages b i) (image_componentImages a j)
      · exact hb.2 (fun e => h (congrArg Sum.inr e))

end Wormholes.Spatial.Germ.Spacetime
