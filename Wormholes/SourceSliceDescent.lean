module

public import Wormholes.SourceCartesian

/-!
# Detection of total arrows by a covering family

Once the base map is fixed, equality of morphisms over that base map can be tested
on any lifts of a covering family. This uses faithfulness of descent
and includes the 𝓧-isomorphisms, even over the identity map.
-/

@[expose] public section

namespace Wormholes.Source
open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe u v u' v' w
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  [∀ S : C, IsGroupoid (F.obj (.mk (op S)))]
  {J : GrothendieckTopology C} [F.IsStack J]
  {X Y : F.CoGrothendieck} {I : Type w} {U : I → F.CoGrothendieck}

theorem hom_ext_of_cover (p : ∀ i, U i ⟶ X)
    (hp : Sieve.ofArrows (fun i => (U i).base) (fun i => (p i).base) ∈ J X.base)
    {a b : X ⟶ Y} (e : a.base = b.base) (h : ∀ i, p i ≫ a = p i ≫ b) :
    a = b := by
  let f := a.base
  obtain ⟨g,hg⟩ := (homOverEquiv (X := X) (Y := Y) f).surjective ⟨b,e.symm⟩
  have bg : homOver (X := X) (Y := Y) f g = b := congrArg Subtype.val hg
  have ag : homOver (X := X) (Y := Y) f a.fiber = a := rfl
  suffices a.fiber = g by rw [← bg, ← this, ag]
  let q := fun i => (p i).base
  have := F.isEquivalence_toDescentData q hp
  apply (F.toDescentData q).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  let c := cartesianLift (F := F) Y.fiber f
  have k : (p i ≫ (ι F X.base).map a.fiber) ≫ c =
      (p i ≫ (ι F X.base).map g) ≫ c := by
    erw [Category.assoc, Category.assoc, ← homOver_factor (X := X) (Y := Y) f a.fiber,
      ← homOver_factor (X := X) (Y := Y) f g, ag, bg]
    exact h i
  have l : p i ≫ (ι F X.base).map a.fiber = p i ≫ (ι F X.base).map g :=
    (factor_base _ c (q i ≫ 𝟙 X.base) rfl).unique ⟨rfl,k⟩ ⟨rfl,rfl⟩
  let Z := domainCartesianLift (F := F) Y.fiber f
  apply (cancel_epi (p i).fiber).mp
  apply homOver_injective (X := U i) (Y := Z) (q i)
  exact (Binary.homOver_post (q i) (U i).fiber (p i).fiber a.fiber).symm.trans
    (l.trans (Binary.homOver_post (q i) (U i).fiber (p i).fiber g))

end Wormholes.Source
