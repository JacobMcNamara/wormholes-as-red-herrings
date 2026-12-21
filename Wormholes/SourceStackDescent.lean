module

public import Wormholes.SourceWeakPushout
public import Wormholes.SourceEmpty

/-!
# Descent for a stack of groupoids

For a stack the restriction functor to descent data is an equivalence.
The gluing arguments use fullness and essential surjectivity for covers
by two monomorphisms, and faithfulness for disjoint covers. These properties
also hold for the path groupoids of a sheaf of spaces. The empty covering
family suffices for the construction of the initial object.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite CategoryTheory.Limits Wormholes.Spatial.Germ

universe v u v' u' h

namespace FullDescent

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}

theorem ofStack [F.IsStack J] [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))] :
    FullDescent F J where
  inhabited hs := fiber_nonempty_of_bot F hs
  unique hs x y := ⟨fiberHomUniqueOfBot F hs x y⟩
  effective {S O X f} _ {p q} sq hf x a := by
    let w := (F.map p.op.toLoc).toFunctor.obj (x false)
    obtain ⟨z,t,e⟩ := Binary.glued_square sq hf x w (𝟙 w) a
    have h := (Binary.square_iff sq x w (𝟙 w) a z t).mp e
    rw [Category.id_comp] at h
    exact ⟨z,t,h⟩
  full {S O X f} _ {p q} sq hf z z' d e := by
    let m := Binary.comparison sq (D := (F.toDescentData f).obj z)
      (E := (F.toDescentData f).obj z') d e
    have := F.isEquivalence_toDescentData f hf
    exact ⟨(F.toDescentData f).preimage m,
      fun i => congrArg (fun k => k.hom i) (Functor.map_preimage _ m)⟩
  disjoint {S O X f} _ {p q} _ hf _ _ _ _ _ e := by
    have := F.isEquivalence_toDescentData f hf
    exact (F.toDescentData f).map_injective (Pseudofunctor.DescentData.hom_ext e)

end FullDescent

namespace FullDescent

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (F : Pseudofunctor (LocallyDiscrete (Spacetime.{u} smoothModel)ᵒᵖ) Cat.{v',u'})
  [FullDescent F (Spacetime.site smoothModel)]

@[instance_reducible] def emptyFiberHomUnique (x y : F.obj (.mk (op (Spacetime.empty smoothModel)))) :
    Unique (x ⟶ y) := (unique (F := F) (empty_cover smoothModel) x y).some

def emptyTotal : F.CoGrothendieck :=
  ⟨Spacetime.empty smoothModel, (inhabited (F := F) (empty_cover smoothModel)).some⟩

def emptyTotalInitial : IsInitial (emptyTotal F) := by
  letI : ∀ x y : F.obj (.mk (op (emptyTotal F).base)), Unique (x ⟶ y) :=
    emptyFiberHomUnique F
  let ha := emptyInitial smoothModel
  refine IsInitial.ofUniqueHom (fun B => ⟨ha.to B.base, default⟩) ?_
  intro B f
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ (ha.hom_ext _ _) (Subsingleton.elim _ _)

end FullDescent

end Wormholes.Source
