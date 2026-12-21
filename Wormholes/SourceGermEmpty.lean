module

public import Wormholes.SourceGerm
public import Wormholes.SourceEmpty

/-!
# The germ of spacetime along ∅ is initial

The 𝓧-manifold over ∅ is initial before taking germs. Every
denominator into this object has a section, so a fraction out of it
equals the germ of its unique global map. The map from the empty 𝓧-manifold to
any empty subset is itself a shrinking.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory CategoryTheory.Limits

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

def emptyGermRep (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) : sources.GermRep :=
  ⟨FullDescent.emptyTotal sources.value,∅⟩

def emptyHom (X : sources.GermRep) : emptyGermRep sources ⟶ X :=
  ⟨(FullDescent.emptyTotalInitial sources.value).to X.ambient, fun _ hx => hx.elim⟩

theorem emptyHom_ext {X : sources.GermRep} (f g : emptyGermRep sources ⟶ X) : f = g :=
  hom_ext ((FullDescent.emptyTotalInitial sources.value).hom_ext _ _)

theorem emptyHom_shrink (X : sources.GermRep) (h : X.carrier = ∅) : shrink sources (emptyHom X) := by
  constructor
  · intro x _ _
    exact (show ULift.{u} Empty from x).down.elim
  · intro y hy
    rw [h] at hy
    exact hy.elim

def emptyGermRepInitial (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) :
    IsInitial ((germs sources).obj (emptyGermRep sources)) := by
  let e := Localization.Construction.objEquiv (shrink sources)
  refine IsInitial.ofUniqueHom (fun Y => (germs sources).map (emptyHom (e.symm Y))) ?_
  intro Y f
  change (germs sources).obj (emptyGermRep sources) ⟶ (germs sources).obj (e.symm Y) at f
  obtain ⟨T,s,_,g,hg⟩ := representative (X := emptyGermRep sources) (Y := e.symm Y) f
  have hs : emptyHom T ≫ s = 𝟙 _ := emptyHom_ext _ _
  have he : emptyHom T ≫ g = emptyHom (e.symm Y) := emptyHom_ext _ _
  calc
    f = (germs sources).map (emptyHom T ≫ s) ≫ f := by rw [hs, (germs sources).map_id, Category.id_comp]
    _ = (germs sources).map (emptyHom (e.symm Y)) := by
      rw [Functor.map_comp, Category.assoc, hg, ← Functor.map_comp, he]

/-- Any two empty subsets, regardless of ambient 𝓧-manifolds, have initial
images in the germ category. -/
def empty_initial (X : sources.GermRep) (h : X.carrier = ∅) : IsInitial ((germs sources).obj X) := by
  have := shrink_iso (emptyHom X) (emptyHom_shrink X h)
  exact (emptyGermRepInitial sources).ofIso (asIso ((germs sources).map (emptyHom X)))

end Wormholes.Source.SmoothStack.GermRep
