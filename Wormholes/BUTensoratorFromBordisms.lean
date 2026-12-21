module

public import WStar.TensoratorDensity
public import WStar.TensoratorExtension
public import Wormholes.BUGeneratingEmbedding
public import Wormholes.BUDensityOfBordisms

/-!
# Constructing the tensorator from naturality on bordisms

The intertwining square is needed only for pairs of bordisms.
Normality gives it on the double commutant and the generating embedding
then extends the tensorator to the Cauchy completion.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.CBU

open scoped CBU CBUvN

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} (cylinders : bordisms.CylinderSemigroup)
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {targetStructure : WStar.Presentation C}

attribute [local irreducible] CBU.instCategory embedding presentation

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

include cylinders in
omit [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C] in
theorem bordisms_determine_normal_maps (targetStructure : WStar.Presentation C) (A B : Obj) :
    presentation.Tests targetStructure (ofBordism.{w} (A := A) (B := B) partitionFunction traceFolds) :=
  fun {_ _} u v hu hv he => ext_of_bordisms cylinders _ u v hu hv he

variable [MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds)]
  [MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds)]
  [MonoidalLinear ℂ (CBU.{w} bordisms partitionFunction traceFolds)]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {H : CBU.{w} bordisms partitionFunction traceFolds ⥤ C} [H.Additive] [H.Linear ℂ] [H.PreservesDagger]

local notation "b[" A "]" => boundary partitionFunction traceFolds A

include cylinders in
theorem tensorator_of_bordisms (h : presentation.Normal targetStructure H)
    (s : (presentation.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).TensorAction) (t : targetStructure.TensorAction)
    (u : ∀ A B, H.obj b[A] ⊗ H.obj b[B] ⟶ H.obj (b[A] ⊗ b[B]))
    (hu : ∀ A B, IsUnitary (u A B))
    (hn : ∀ {A B V W} (f : bordisms.Hom A B) (g : bordisms.Hom V W),
      (H.map (ofBordism partitionFunction traceFolds f) ⊗ₘ H.map (ofBordism partitionFunction traceFolds g)) ≫
        u B W =
        u A V ≫ H.map (ofBordism partitionFunction traceFolds f ⊗ₘ ofBordism partitionFunction traceFolds g)) :
    ∃ m : WStar.Tensorator H, ∀ A B, (m.app b[A] b[B]).hom = u A B := by
  have tests : ∀ A B, presentation.Tests targetStructure (ofBordism.{w} (A := A)
    (B := B) partitionFunction traceFolds) :=
    bordisms_determine_normal_maps.{w} cylinders targetStructure
  obtain ⟨m, hm⟩ := embedding_generates.{w}.extend_tensorator h s t
    (fun X Y => u X.obj Y.obj) (fun X Y => hu X.obj Y.obj)
    (fun {X Y V W} f g =>
      WStar.Presentation.Tests.tensorator (tests X.obj Y.obj) (tests V.obj W.obj) h s.toTensorNormal
        t.toTensorNormal
        (u X.obj V.obj) (u Y.obj W.obj) hn (embedding.map f) (embedding.map g))
  exact ⟨m, fun A B => hm ⟨A⟩ ⟨B⟩⟩

end Wormholes.TracePairingData.CBU
