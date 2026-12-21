module

public import Wormholes.BUExtendedFunctor
public import Wormholes.BUSectorEquivNaturality
public import Wormholes.BUTensorGrouping

/-!
# The value of 𝒵 on ιA

For each simple μ the normalized unitary identifies the multiplicity
space of μ in ιA with ℋ_A^μ. Taking the direct sum gives the unitary
𝒵(ιA) ≃ ℋ̃_A of (9.10), natural for the double commutant.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)


attribute [local irreducible] CBU.instCategory embedding sectorEquivOfEmbedding

theorem lpReindex_same {I : Type*} {E targetSpaces : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (targetSpaces i)] [∀ i, NormedSpace ℂ (targetSpaces i)]
    (e : ∀ i, E i ≃ₗᵢ[ℂ] targetSpaces i) (x : lp E 2) (i : I) :
    BUSum.lpReindexUnitary (E := E) (F := targetSpaces) (Equiv.refl I) e x i = e i (x i) := rfl

def extendedBoundary (A : Obj) : extendedSpace sectors cylinders (embedding.{w}.obj (⟨A⟩ :
    CBUvN bordisms partitionFunction traceFolds)) ≃ₗᵢ[ℂ] sectors.extendedHilbert cylinders A :=
  BUSum.lpReindexUnitary
    (E := fun d : sectors.SectorFiberIndex cylinders => sectorHilbert sectors cylinders d.1 (embedding.{w}.obj
      (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)))
    (F := fun d : sectors.SectorFiberIndex cylinders => sectors.HSFromSector cylinders d.1 A)
    (Equiv.refl _) (fun d => manifoldSectorEquiv.{w} sectors cylinders d.1 A)

theorem extendedBoundary_apply (A : Obj) (x : extendedSpace sectors cylinders (embedding.{w}.obj (⟨A⟩ :
    CBUvN bordisms partitionFunction traceFolds))) (d : sectors.SectorFiberIndex cylinders) :
    extendedBoundary sectors cylinders A x d = manifoldSectorEquiv sectors cylinders d.1 A (x d) :=
  lpReindex_same
    (E := fun d : sectors.SectorFiberIndex cylinders => sectorHilbert sectors cylinders d.1 (embedding.{w}.obj
      (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)))
    (targetSpaces := fun d : sectors.SectorFiberIndex cylinders => sectors.HSFromSector cylinders d.1 A)
    (fun d => manifoldSectorEquiv.{w} sectors cylinders d.1 A) x d

theorem extendedBoundary_natural {A B : Obj}
    (f : (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨B⟩)
    (x : extendedSpace sectors cylinders (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction
      traceFolds))) :
    extendedBoundary sectors cylinders B (extendedMap sectors cylinders (embedding.{w}.map f) x) =
      sectors.fiberMap cylinders (A := A) (B := B) f.val f.property (extendedBoundary sectors cylinders A
        x) := by
  apply lp.ext
  funext d
  have h := manifoldSectorEquiv_natural.{w} sectors cylinders d.1 (A := A) (B := B) f (x d)
  have e := extendedBoundary_apply sectors cylinders A x d
  have h' := SectorRepresentatives.fiberMap_apply sectors cylinders (A := A) (B := B) f.val f.property
    (extendedBoundary sectors cylinders A x) d
  refine (extendedBoundary_apply sectors cylinders B (extendedMap sectors cylinders (embedding.map f) x)
    d).trans ?_
  exact h.trans ((congrArg (sectors.hsSectorMap cylinders d.1 (A := A)
    (B := B) f.val f.property) e.symm).trans h'.symm)

end Wormholes.TracePairingData.CBU
