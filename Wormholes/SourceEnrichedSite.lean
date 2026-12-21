module

public import Wormholes.SourceEnrichedFlabby
public import Wormholes.SourceStack

/-!
# Descent on the smooth site for fibrant split groupoids

Images of local diffeomorphisms are open. Consequently any family
covers the open union of its images, and every covering sieve contains
a covering family of open embeddings. These two facts reduce stack
descent to the ordinary sheaf conditions and lifting of isomorphisms
along open restrictions.
-/

@[expose] public section

namespace Wormholes.Source.Change

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe t u v h u' v'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {F : (Spacetime.{u} smoothModel)ᵒᵖ ⥤ Cat.{v',u'}}

theorem flabby_on_opens [F.toPseudofunctor'.IsPrestack (Spacetime.site smoothModel)]
    (ho : Presheaf.IsSheaf (Spacetime.site smoothModel) (F ⋙ Cat.objects))
    (hl : ∀ (S : Spacetime.{u} smoothModel) (U : Opens S.space), LiftsChanges F (S.incl U)) :
    Flabby.{t} F := by
  refine Flabby.of_factorizations ho ?_
  intro S ι X f
  let U : Opens S.space := ⟨⋃ i, Set.range (f i).toFun,
    isOpen_iUnion fun i => (f i).etale.isOpen_range⟩
  let g (i : ι) := Spacetime.openLiftTo U (f i) (fun x =>
    Set.mem_iUnion.mpr ⟨i,x,rfl⟩)
  refine ⟨S.openPart U,S.incl U,g,?_,fun _ => rfl,hl S U⟩
  apply (Spacetime.mem_site_iff _).mpr
  intro x
  obtain ⟨i,z,hz⟩ := Set.mem_iUnion.mp x.property
  exact ⟨X i,g i,Sieve.ofArrows_mk X g i,z,Subtype.ext hz⟩

theorem stack_on_opens [F.toPseudofunctor'.IsPrestack (Spacetime.site smoothModel)]
    [∀ X : Spacetime.{u} smoothModel, IsGroupoid (F.obj (op X))]
    (ho : Presheaf.IsSheaf (Spacetime.site smoothModel) (F ⋙ Cat.objects))
    (hl : ∀ (S : Spacetime.{u} smoothModel) (U : Opens S.space), LiftsChanges F (S.incl U)) :
    F.toPseudofunctor'.IsStack (Spacetime.site smoothModel) := by
  apply stack.{u} ho (flabby_on_opens ho hl)
  intro S R hR
  choose U hU h using (Spacetime.mem_site_iff_opens R).mp hR
  exact ⟨S.space,fun x => S.openPart (U x),fun x => S.incl (U x),fun _ => inferInstance,
    (S.openFamily_mem_site_iff U).mpr (fun x => ⟨x,hU x⟩),h⟩

end Wormholes.Source.Change
