module

public import Wormholes.ProjectorImageDual
public import Wormholes.HSProjectorSupport
public import Wormholes.HSProjectorOperations

/-!
# Transpose on the endomorphisms of a represented projection

Transpose exchanges the two support conditions. Its restriction is a
complex linear equivalence onto the endomorphisms of the dual object.
It preserves the identity and dagger and reverses composition.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector)

/-- The left support equation becomes the right equation and conversely. -/
theorem transposeEnd_supported (a : bordisms.HSHom partitionFunction X.obj X.obj) :
    let t := symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj
    (compose partitionFunction traceFolds _ _ _ (t a) (t x.ket) = t a ∧ compose partitionFunction traceFolds
      _ _ _ (t x.ket) (t a) = t a) ↔
      (compose partitionFunction traceFolds _ _ _ a x.ket = a ∧ compose partitionFunction traceFolds _ _ _
        x.ket a = a) := by
  dsimp only
  rw [← symmetricLaws.ketBoundaryIsos.transposeEnd_compose partitionFunction traceFolds symmetricLaws.glue,
    ← symmetricLaws.ketBoundaryIsos.transposeEnd_compose partitionFunction traceFolds symmetricLaws.glue,
    (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj).injective.eq_iff,
    (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj).injective.eq_iff, and_comm]

theorem dualEndHom_supported (f : X ⟶ X) :
    let a := symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj (x.outKet f)
    compose partitionFunction traceFolds _ _ _ a (symmetricLaws.dualHSProjector x).ket = a ∧
      compose partitionFunction traceFolds _ _ _ (symmetricLaws.dualHSProjector x).ket a = a :=
  (symmetricLaws.transposeEnd_supported x _).mpr
    ⟨x.outKet_compose_ket cylinders f, x.support_in cylinders f _ (x.outKet_regular f)⟩

/-- Transpose an endomorphism on the level of its regular representative. -/
def dualEndHom (f : X ⟶ X) : symmetricLaws.dualObj x ⟶ symmetricLaws.dualObj x :=
  (symmetricLaws.dualHSProjector x).ketHom (symmetricLaws.dualHSProjector x) _
    (symmetricLaws.dualEndHom_supported x f).1 (symmetricLaws.dualEndHom_supported x f).2

theorem dualEndHom_ket (f : X ⟶ X) :
    (symmetricLaws.dualHSProjector x).outKet (symmetricLaws.dualEndHom x f) =
      symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj (x.outKet f) :=
  (symmetricLaws.dualHSProjector x).outKet_ketHom _ cylinders _ _ _

theorem dualEndHom_id : symmetricLaws.dualEndHom x (𝟙 X) = 𝟙 (symmetricLaws.dualObj x) := by
  apply (symmetricLaws.dualHSProjector x).outKet_injective
  rw [symmetricLaws.dualEndHom_ket, x.outKet_id cylinders, (symmetricLaws.dualHSProjector x).outKet_id
    cylinders, symmetricLaws.dualHSProjector_ket]

theorem dualEndHom_comp (f g : X ⟶ X) :
    symmetricLaws.dualEndHom x (f ≫ g) = symmetricLaws.dualEndHom x g ≫ symmetricLaws.dualEndHom x f := by
  apply (symmetricLaws.dualHSProjector x).outKet_injective
  rw [(symmetricLaws.dualHSProjector x).outKet_comp cylinders (symmetricLaws.dualHSProjector x),
    symmetricLaws.dualEndHom_ket,
    symmetricLaws.dualEndHom_ket, symmetricLaws.dualEndHom_ket, x.outKet_comp cylinders x,
    symmetricLaws.ketBoundaryIsos.transposeEnd_compose partitionFunction traceFolds symmetricLaws.glue]
  rfl

theorem dualEndHom_dagger (f : X ⟶ X) :
    symmetricLaws.dualEndHom x (imageDagger partitionFunction traceFolds f) = imageDagger partitionFunction
      traceFolds (symmetricLaws.dualEndHom x f) := by
  apply (symmetricLaws.dualHSProjector x).outKet_injective
  rw [(symmetricLaws.dualHSProjector x).outKet_dagger cylinders (symmetricLaws.dualHSProjector x),
    symmetricLaws.dualEndHom_ket,
    symmetricLaws.dualEndHom_ket, x.outKet_dagger cylinders x]
  exact (symmetricLaws.ketBoundaryIsos.transposeEnd_dagger partitionFunction traceFolds symmetricLaws.glue
    _).symm

theorem undualEndHom_supported (g : symmetricLaws.dualObj x ⟶ symmetricLaws.dualObj x) :
    let a := (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj).symm
      ((symmetricLaws.dualHSProjector x).outKet g)
    compose partitionFunction traceFolds _ _ _ a x.ket = a ∧ compose partitionFunction traceFolds _ _ _ x.ket
      a = a := by
  dsimp only
  apply (symmetricLaws.transposeEnd_supported x _).mp
  rw [(symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj).apply_symm_apply
    ((symmetricLaws.dualHSProjector x).outKet g)]
  exact ⟨(symmetricLaws.dualHSProjector x).outKet_compose_ket cylinders g,
    (symmetricLaws.dualHSProjector x).support_in cylinders g _ ((symmetricLaws.dualHSProjector
      x).outKet_regular g)⟩

/-- Transport a dual endomorphism back via the inverse completed transpose. -/
def undualEndHom (g : symmetricLaws.dualObj x ⟶ symmetricLaws.dualObj x) : X ⟶ X :=
  x.ketHom x _ (symmetricLaws.undualEndHom_supported x g).1 (symmetricLaws.undualEndHom_supported x g).2

theorem undualEndHom_ket (g : symmetricLaws.dualObj x ⟶ symmetricLaws.dualObj x) :
    x.outKet (symmetricLaws.undualEndHom x g) =
      (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj).symm ((symmetricLaws.dualHSProjector
        x).outKet g) :=
  x.outKet_ketHom _ cylinders _ _ _

/-- The complex linear equivalence induced by transpose on supported endomorphisms. -/
def dualEndEquiv : (X ⟶ X) ≃ₗ[ℂ] (symmetricLaws.dualObj x ⟶ symmetricLaws.dualObj x) where
  toFun := symmetricLaws.dualEndHom x
  invFun := symmetricLaws.undualEndHom x
  left_inv f := by
    apply x.outKet_injective
    rw [symmetricLaws.undualEndHom_ket, symmetricLaws.dualEndHom_ket, LinearIsometryEquiv.symm_apply_apply]
  right_inv g := by
    apply (symmetricLaws.dualHSProjector x).outKet_injective
    rw [symmetricLaws.dualEndHom_ket, symmetricLaws.undualEndHom_ket]
    exact (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj).apply_symm_apply _
  map_add' f g := by
    apply (symmetricLaws.dualHSProjector x).outKet_injective
    rw [(symmetricLaws.dualHSProjector x).outKet_add, symmetricLaws.dualEndHom_ket, symmetricLaws.dualEndHom_ket,
      symmetricLaws.dualEndHom_ket, x.outKet_add, map_add]
    rfl
  map_smul' c f := by
    apply (symmetricLaws.dualHSProjector x).outKet_injective
    rw [(symmetricLaws.dualHSProjector x).outKet_smul, symmetricLaws.dualEndHom_ket,
      symmetricLaws.dualEndHom_ket,
      x.outKet_smul, map_smul]
    rfl

@[simp] theorem dualEndEquiv_apply (f : X ⟶ X) :
    symmetricLaws.dualEndEquiv x f = symmetricLaws.dualEndHom x f := rfl

theorem dualEndEquiv_symm_ket (g : symmetricLaws.dualObj x ⟶ symmetricLaws.dualObj x) :
    x.outKet ((symmetricLaws.dualEndEquiv x).symm g) =
      (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction X.obj).symm ((symmetricLaws.dualHSProjector
        x).outKet g) :=
  symmetricLaws.undualEndHom_ket x g

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
