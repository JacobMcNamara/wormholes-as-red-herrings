module

public import Wormholes.BUVonNeumannNaturality
public import Wormholes.BUVonNeumannNormalFunctor

/-!
# The universal property on the regular double commutant

The normal extension of a bounded nondegenerate core functor is
unique over its given restriction. Every comparison on the geometric
generators extends uniquely, retaining the very same components.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped Topology WStar.HomNorm

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {cylinders :
    bordisms.CylinderSemigroup}
  {𝒵 : BordismDaggerFunctor bordisms C} {A B E V : Obj}

variable {targetStructure : WStar.Presentation C} (h : 𝒵.OperatorNormBound partitionFunction traceFolds)
  (n : 𝒵.Nondegenerate targetStructure cylinders)

open scoped CBUvN

variable (targetFunctor : CBUvN bordisms partitionFunction traceFolds ⥤ C) [targetFunctor.Additive] [targetFunctor.Linear ℂ] [targetFunctor.PreservesDagger]

/-- Any intertwiner on the geometric generators extends uniquely. -/
theorem existsUnique_intertwiner
    (u : ∀ A, 𝒵.obj A ⟶ targetFunctor.obj ⟨A⟩)
    (hu : ∀ {A B : Obj} (f : bordisms.Hom A B), 𝒵.map f ≫ u B =
      u A ≫ targetFunctor.map (X := ⟨A⟩) (Y := ⟨B⟩) (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction
        f))) :
    ∃! α : vNExtension h n ⟶ targetFunctor, ∀ A, α.app ⟨A⟩ = u A := by
  refine ⟨⟨fun X => u X.obj, fun {X Y} T => natural_vNExtension h n targetFunctor u hu X Y T⟩,
    fun _ => rfl, ?_⟩
  intro β hβ
  apply NatTrans.ext
  funext X
  exact hβ X.obj

/-- Isomorphisms on the core lift uniquely. A unitary family lifts to
a unitary isomorphism since the components are unchanged. -/
theorem existsUnique_comparison
    (u : ∀ A, 𝒵.obj A ≅ targetFunctor.obj ⟨A⟩)
    (hu : ∀ {A B : Obj} (f : bordisms.Hom A B), 𝒵.map f ≫ (u B).hom =
      (u A).hom ≫ targetFunctor.map (X := ⟨A⟩) (Y := ⟨B⟩) (vNOfHS partitionFunction traceFolds (bordisms.ket
        partitionFunction f))) :
    ∃! α : vNExtension h n ≅ targetFunctor, ∀ A, α.app ⟨A⟩ = u A := by
  refine ⟨NatIso.ofComponents (fun X => u X.obj)
    (fun {X Y} T => natural_vNExtension h n targetFunctor (fun A => (u A).hom) hu X Y T),
    fun _ => rfl, ?_⟩
  intro β hβ
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact congrArg Iso.hom (hβ X.obj)

end Wormholes.TracePairingData.BordismDaggerFunctor
