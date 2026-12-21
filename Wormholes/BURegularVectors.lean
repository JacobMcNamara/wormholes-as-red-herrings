module

public import Wormholes.BUSectorIndex
public import Wormholes.MultiplierProduct

/-!
# Hilbert–Schmidt morphisms and their restrictions to sectors

Left multiplication by a morphism in 𝒞_BU^HS determines a morphism
between the corresponding identity projectors. Its restrictions to
the simple sectors determine the original Hilbert–Schmidt morphism.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Regular left multiplication with both identity projections displayed. -/
def regularArrow (x : bordisms.HSHom partitionFunction A B) :
    identityProjector partitionFunction traceFolds A ⟶ identityProjector partitionFunction traceFolds B :=
  ⟨regularL partitionFunction traceFolds x, regularL_inBicommutant partitionFunction traceFolds x, fun _ _ =>
    rfl, fun _ _ => rfl⟩

theorem regularArrow_val (x : bordisms.HSHom partitionFunction A B) :
    (regularArrow partitionFunction traceFolds x).val = regularL partitionFunction traceFolds x := rfl

theorem regularArrow_injective (cylinders : bordisms.CylinderSemigroup) :
    Function.Injective (regularArrow (A := A) (B := B) partitionFunction traceFolds) := by
  intro x y h
  apply regularL_injective partitionFunction traceFolds cylinders
  exact congrArg (fun f : identityProjector partitionFunction traceFolds A ⟶
    identityProjector partitionFunction traceFolds B => f.val) h

@[simp] theorem regularArrow_zero : regularArrow partitionFunction traceFolds (0 : bordisms.HSHom partitionFunction A B) = 0 := by
  apply Subtype.ext
  funext E
  exact map_zero (compose partitionFunction traceFolds E A B)

theorem regularArrow_add (x y : bordisms.HSHom partitionFunction A B) :
    regularArrow partitionFunction traceFolds (x + y) = regularArrow partitionFunction traceFolds x +
      regularArrow partitionFunction traceFolds y := by
  apply Subtype.ext
  funext E
  exact map_add (compose partitionFunction traceFolds E A B) x y

theorem regularArrow_smul (c : ℂ) (x : bordisms.HSHom partitionFunction A B) :
    regularArrow partitionFunction traceFolds (c • x) = c • regularArrow partitionFunction traceFolds x := by
  apply Subtype.ext
  funext E
  exact map_smul (compose partitionFunction traceFolds E A B) c x

theorem regularArrow_norm_le (x : bordisms.HSHom partitionFunction A B) :
    ‖regularArrow partitionFunction traceFolds x‖ ≤ ‖x‖ := vNOfHS_norm_le partitionFunction traceFolds x

theorem regularArrow_comp (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction B C) :
    regularArrow partitionFunction traceFolds (compose partitionFunction traceFolds A B C g f) =
      regularArrow partitionFunction traceFolds f ≫ regularArrow partitionFunction traceFolds g :=
  Subtype.ext (regularL_compose partitionFunction traceFolds f g)

theorem regularArrow_dagger (f : bordisms.HSHom partitionFunction A B) :
    regularArrow partitionFunction traceFolds (bordisms.dagger partitionFunction f) =
      imageDagger partitionFunction traceFolds (regularArrow partitionFunction traceFolds f) := by
  apply Subtype.ext
  funext E
  exact (compose_adjoint partitionFunction traceFolds E f).symm

variable {partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
  (cylinders : bordisms.CylinderSemigroup)

include cylinders in
/-- Sector detection descends along the fully faithful projection embedding. -/
theorem image_sector_hom_ext {X Y : ProjectorImage bordisms partitionFunction traceFolds} {f g : X ⟶ Y}
    (h : ∀ i (u : sectors.rep i ⟶ X), u ≫ f = u ≫ g) : f = g := by
  apply (imageEmbedding.{0} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds)).map_injective
  apply sector_hom_ext sectors cylinders
  intro i u
  obtain ⟨v, rfl⟩ := imageEmbedding.{0}.map_surjective (X := sectors.rep i) (Y := X) u
  rw [← Functor.map_comp, ← Functor.map_comp, h i v]

include cylinders in
/-- All restrictions to simple sectors together detect a completed vector. -/
theorem regularArrow_ext {x y : bordisms.HSHom partitionFunction A B}
    (h : ∀ i (g : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A),
      g ≫ regularArrow partitionFunction traceFolds x = g ≫ regularArrow partitionFunction traceFolds y) :
        x = y :=
  regularArrow_injective partitionFunction traceFolds cylinders (image_sector_hom_ext sectors cylinders h)

end Wormholes.TracePairingData.CBU
