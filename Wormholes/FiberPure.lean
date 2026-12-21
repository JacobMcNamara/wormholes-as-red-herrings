module

public import Wormholes.FiberTensorGram
public import Wormholes.TensorGenSpan
public import Wormholes.GramBilinear

/-!
# An isometric bilinear product with dense span on arbitrary boundaries
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)

theorem exists_fiberPure (A B : Obj) :
    ∃ p : sectors.extendedHilbert cylinders A →L[ℂ] sectors.extendedHilbert cylinders B →L[ℂ]
      sectors.extendedHilbert cylinders (disjointUnion.obj A B),
      (∀ x y, p (sectors.basic cylinders A x) (sectors.basic cylinders B y) =
        symmetricLaws.tensorBasic sectors tensorators A B x y) ∧
      ∀ x y z w, inner ℂ (p x z) (p y w) = inner ℂ x y * inner ℂ z w :=
  exists_bilinear_of_gram (sectors.basic cylinders A) (sectors.basic cylinders B)
    (symmetricLaws.tensorBasic sectors tensorators A B)
    (sectors.basic_dense cylinders A) (sectors.basic_dense cylinders B)
      (symmetricLaws.tensorBasic_gram sectors tensorators A B)

/-- Tensor products on the whole Hilbert space of each boundary. -/
def fiberPure (A B : Obj) : sectors.extendedHilbert cylinders A →L[ℂ] sectors.extendedHilbert cylinders
    B →L[ℂ] sectors.extendedHilbert cylinders (disjointUnion.obj A B) :=
  Classical.choose (symmetricLaws.exists_fiberPure sectors tensorators A B)

theorem fiberPure_basic (A B : Obj) (x : sectors.BasisTensorIndex cylinders A)
    (y : sectors.BasisTensorIndex cylinders B) :
    symmetricLaws.fiberPure sectors tensorators A B (sectors.basic cylinders A x)
      (sectors.basic cylinders B y) = symmetricLaws.tensorBasic sectors tensorators A B x y :=
  (Classical.choose_spec (symmetricLaws.exists_fiberPure sectors tensorators A B)).1 x y

theorem fiberPure_inner (A B : Obj) (x x' : sectors.extendedHilbert cylinders A)
    (y y' : sectors.extendedHilbert cylinders B) :
    inner ℂ (symmetricLaws.fiberPure sectors tensorators A B x y) (symmetricLaws.fiberPure sectors tensorators
      A B x' y') =
      inner ℂ x x' * inner ℂ y y' :=
  (Classical.choose_spec (symmetricLaws.exists_fiberPure sectors tensorators A B)).2 x x' y y'

theorem fiberPure_dense (A B : Obj) :
    (Submodule.span ℂ {symmetricLaws.fiberPure sectors tensorators A B x y | (x :
      sectors.extendedHilbert cylinders A) (y : sectors.extendedHilbert cylinders B)}).topologicalClosure =
      ⊤ := by
  apply symmetricLaws.tensorBasic_span sectors tensorators A B _ (Submodule.isClosed_topologicalClosure _)
  intro x y
  rw [← symmetricLaws.fiberPure_basic]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_,_,rfl⟩)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
