module

public import Wormholes.BUDaggerDualTensor
public import Wormholes.BUFiniteDimensional

/-!
# The monoidal dagger on the finite part

The adjoint on the full subcategory is induced by the operator adjoint
of the ambient category. Its coherence identities are inherited from
the unitary structural maps of disjoint union.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes

section

variable {K : Type*} [Category* K] [MonoidalCategory K] (P : ObjectProperty K)
  [P.IsMonoidal] {d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)}

theorem MonoidalDaggerLaws.restrict (L : MonoidalDaggerLaws d) :
    MonoidalDaggerLaws (K := P.FullSubcategory) (fun f => ObjectProperty.homMk (d f.hom)) where
  id X := ObjectProperty.hom_ext P (L.id X.obj)
  comp f g := ObjectProperty.hom_ext P (L.comp f.hom g.hom)
  invol f := ObjectProperty.hom_ext P (L.invol f.hom)
  tensor f g := ObjectProperty.hom_ext P (L.tensor f.hom g.hom)
  left X := ObjectProperty.hom_ext P (L.left X.obj)
  right X := ObjectProperty.hom_ext P (L.right X.obj)
  assoc X Y V := ObjectProperty.hom_ext P (L.assoc X.obj Y.obj V.obj)

end

namespace TracePairingData.CBU

set_option maxHeartbeats 65000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y : CBUfd.{w} cylinders partitionFunction traceFolds}

open MonoidalCategory

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


private theorem dagger_inv {X Y : CBU.{w} bordisms partitionFunction traceFolds} (e : X ≅ Y)
    (h : e.inv = dagger e.hom) : dagger e.inv = e.hom := by
  rw [h, dagger_dagger]

theorem monoidalDagger (C : boundaryOps.FaithfulCarrier) (unitorLaws : boundaryOps.UnitorLaws) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    MonoidalDaggerLaws (K := CBU.{w} bordisms partitionFunction traceFolds) dagger := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  exact {
    id := fun A => dagger_id A
    comp := fun f g => dagger_comp f g
    invol := fun f => dagger_dagger f
    tensor := fun f g => (tensorMap_dagger symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue f g).symm
    left := fun A => dagger_inv _ (insertL_unitary symmetricLaws unitorLaws A)
    right := fun A => dagger_inv _ (insertR_unitary symmetricLaws unitorLaws A)
    assoc := fun A B V => (tensorAssoc_unitary symmetricLaws A B V).symm }

def finiteDagger (f : X ⟶ Y) : Y ⟶ X := ObjectProperty.homMk (dagger f.hom)

theorem finiteMonoidalDagger :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    MonoidalDaggerLaws (K := CBUfd.{w} cylinders partitionFunction traceFolds) finiteDagger := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact (monoidalDagger symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws).restrict
    (finiteObjects cylinders)

end TracePairingData.CBU

end Wormholes
