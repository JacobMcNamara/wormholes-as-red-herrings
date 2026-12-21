module

public import Wormholes.BUGeneratingEmbedding
public import Wormholes.BUVonNeumannUniversalProperty
public import WStar.CauchyExtension
public import WStar.ExtensionComparison

/-!
# Extending from 𝒞_BU^vN to 𝒞_BU (Lemma C.3)

When 𝒟 is W*-Cauchy complete the normal †-functor of (C.6)
extends over images of projectors and orthogonal direct sums.
We specify the restriction to bordisms by a unitary natural
isomorphism. This makes the uniqueness assertion precise even
when the target admits different presentations of the same image
or direct sum.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]

open scoped CBU CBUvN

/-- A normal linear †-functor 𝒞_BU → 𝒟 and a unitary natural
identification of its restriction with F. -/
structure WStarExtension (𝒵 : BordismDaggerFunctor bordisms C) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (targetStructure : WStar.Presentation C) where
  functor : CBU.{w} bordisms partitionFunction traceFolds ⥤ C
  [additive : functor.Additive]
  [linear : functor.Linear ℂ]
  [dagger : functor.PreservesDagger]
  normal : CBU.presentation.Normal targetStructure functor
  restriction : ∀ A, 𝒵.obj A ≅ functor.obj (CBU.embedding.obj ⟨A⟩)
  unitary : ∀ A, IsUnitary (restriction A).hom
  natural : ∀ {A B} (f : bordisms.Hom A B), 𝒵.map f ≫ (restriction B).hom =
    (restriction A).hom ≫ functor.map (CBU.embedding.map (X := ⟨A⟩) (Y := ⟨B⟩)
      (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction f)))

attribute [instance] WStarExtension.additive WStarExtension.linear WStarExtension.dagger

variable {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {cylinders :
  bordisms.CylinderSemigroup}
  {𝒵 : BordismDaggerFunctor bordisms C} {targetStructure : WStar.Presentation C}
  (h : 𝒵.OperatorNormBound partitionFunction traceFolds) (n : 𝒵.Nondegenerate targetStructure cylinders)


namespace WStarExtension

/-- A comparison for the double commutant restricts to the given
comparison on bordisms. -/
def ofExtension (E : WStar.Extension CBU.presentation targetStructure CBU.embedding.{w} (vNExtension h n)) :
    WStarExtension.{w} 𝒵 partitionFunction traceFolds targetStructure where
  functor := E.functor
  normal := E.normal
  restriction A := E.restriction.app ⟨A⟩
  unitary A := E.unitary ⟨A⟩
  natural {A B} f := by
    have ht := E.restriction.hom.naturality (X := ⟨A⟩) (Y := ⟨B⟩)
      (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction f))
    rw [vNExtension_map] at ht
    exact ht

variable (E N : WStarExtension.{w} 𝒵 partitionFunction traceFolds targetStructure)

/-- Conversely, an intertwiner on the core is natural on the entire
fully faithful family. -/
def toExtension : WStar.Extension CBU.presentation targetStructure CBU.embedding.{w} (vNExtension h n) where
  functor := E.functor
  normal := E.normal
  restriction := NatIso.ofComponents (fun X => E.restriction X.obj)
    (fun {X Y} f => natural_vNExtension h n (CBU.embedding.{w} ⋙ E.functor)
      (fun A => (E.restriction A).hom) E.natural X Y f)
  unitary X := E.unitary X.obj

include h n in
theorem existsUnique_comparison :
    ∃! e : E.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧
      ∀ A, (E.restriction A).hom ≫ e.hom.app (CBU.embedding.{w}.obj ⟨A⟩) = (N.restriction A).hom := by
  obtain ⟨e, ⟨he, hr⟩, hu⟩ := (E.toExtension h n).existsUnique_comparison
    (N.toExtension h n) CBU.embedding_generates
  exact ⟨e, ⟨he, fun A => hr ⟨A⟩⟩, fun t ht => hu t ⟨ht.1, fun X => ht.2 X.obj⟩⟩

end WStarExtension

include h n in
/-- The Cauchy complete case of the multiplier extension lemma. -/
theorem exists_extension (c : WStar.IsCauchyComplete.{w} C) :
    Nonempty (WStarExtension.{w} 𝒵 partitionFunction traceFolds targetStructure) := by
  obtain ⟨E⟩ := WStar.CauchyLift.exists_extension
    (normalOn_vNExtension.{w} h n) CBU.embedding_generates c
  exact ⟨WStarExtension.ofExtension h n E⟩

include h n in
theorem universal_extension (c : WStar.IsCauchyComplete.{w} C) :
    ∃ E : WStarExtension.{w} 𝒵 partitionFunction traceFolds targetStructure, ∀ N :
      WStarExtension.{w} 𝒵 partitionFunction traceFolds targetStructure,
      ∃! e : E.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧
        ∀ A, (E.restriction A).hom ≫ e.hom.app (CBU.embedding.{w}.obj ⟨A⟩) = (N.restriction A).hom := by
  obtain ⟨E⟩ := exists_extension h n c
  exact ⟨E, fun N => E.existsUnique_comparison h n N⟩

end Wormholes.TracePairingData.BordismDaggerFunctor
