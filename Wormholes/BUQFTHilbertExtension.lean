module

public import WStar.ExtensionFaithful
public import WStar.HilbertCompletion
public import Wormholes.BUQFTHilbertNormal
public import Wormholes.BUWStarExtension

/-!
# Extending Hilbert space realizations to the baby universe category

Take orthogonal sums indexed in the universe of the state spaces.
The extension is a faithful normal linear dagger functor. The comparison
between any two extensions is fixed by the specified identifications
on bordisms.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h hb e

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {A B : Obj}

open scoped CBUvN CBU

abbrev HilbertExtension (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (traceFolds : bordisms.TraceFolds) :=
  evolution.hilbertBordismFunctor.WStarExtension.{h} partitionFunction traceFolds WStar.Hilbert.presentation

variable (traceFolds : bordisms.TraceFolds) (K : ∀ A B, evolution.HomKetData.{h,hb,e} A B)

include K

theorem hilbertExtension_faithful (E : evolution.HilbertExtension traceFolds) : E.functor.Faithful := by
  let := hilbertVnExtension_faithful traceFolds K
  exact (E.toExtension (hilbertBordismFunctor_bounded traceFolds K)
    evolution.hilbertBordismFunctor_nondegenerate).faithful
    CBU.embedding_generates

theorem hilbertExtension_norm (E : evolution.HilbertExtension traceFolds)
    {X Y : CBU.{h} bordisms partitionFunction traceFolds} (f : X ⟶ Y) : ‖E.functor.map f‖ = ‖f‖ := by
  let := hilbertExtension_faithful traceFolds K E
  exact E.functor.norm_map f

/-- Normal extension and unique unitary comparison, including all sums
and all projection images in the chosen universe. -/
theorem universal_hilbertExtension :
    ∃ E : evolution.HilbertExtension traceFolds, E.functor.Faithful ∧
      ∀ N : evolution.HilbertExtension traceFolds, ∃! e : E.functor ≅ N.functor,
        (∀ X, IsUnitary (e.hom.app X)) ∧
        ∀ A, (E.restriction A).hom ≫ e.hom.app (CBU.embedding.obj ⟨A⟩) =
          (N.restriction A).hom := by
  obtain ⟨E, hu⟩ := BordismDaggerFunctor.universal_extension
    (hilbertBordismFunctor_bounded traceFolds K) evolution.hilbertBordismFunctor_nondegenerate
      WStar.Hilbert.isCauchyComplete
  exact ⟨E, hilbertExtension_faithful traceFolds K E, hu⟩

end Wormholes.TracePairingData.EuclideanEvolution
