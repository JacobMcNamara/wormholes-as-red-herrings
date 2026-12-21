module

public import Wormholes.ProjectorImageIsos

/-!
# Regular witnesses for projection objects

Faithfulness of the regular representation transfers the projection laws
to its representing ket. A witness at either endpoint also supplies a
regular representative of every arrow at that endpoint.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.ProjectorImage

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

section

variable (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) {A : Obj}
  (a : bordisms.HSHom partitionFunction A A) (hsa : bordisms.dagger partitionFunction a = a) (hidem :
    compose partitionFunction traceFolds A A A a a = a)

/-- The projection object cut out by a self-adjoint idempotent Hilbert arrow. -/
def ofKet : ProjectorImage bordisms partitionFunction traceFolds :=
  ⟨A, regularL partitionFunction traceFolds a, regularL_isProjector partitionFunction traceFolds hsa hidem⟩

/-- The original arrow witnesses its own regular projection. -/
def hsProjectorOfKet : (ofKet partitionFunction traceFolds a hsa hidem).HSProjector :=
  ⟨a, rfl⟩

@[simp] theorem hsProjectorOfKet_ket : (hsProjectorOfKet partitionFunction traceFolds a hsa hidem).ket = a := rfl

end

namespace HSProjector

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds} (w : X.HSProjector) (cylinders :
  bordisms.CylinderSemigroup)

include cylinders in
theorem self : bordisms.dagger partitionFunction w.ket = w.ket := by
  apply regularL_injective partitionFunction traceFolds cylinders
  funext A
  change compose partitionFunction traceFolds A X.obj X.obj (bordisms.dagger partitionFunction w.ket) = _
  rw [← compose_adjoint]
  change (regularL partitionFunction traceFolds w.ket A).adjoint = regularL partitionFunction traceFolds w.ket A
  rw [w.eq, X.isProjector.self]

include cylinders in
/-- The source witness acts as a right identity on every represented outgoing arrow. -/
theorem support_out (f : X ⟶ Y) (a : bordisms.HSHom partitionFunction X.obj Y.obj)
    (ha : regularL partitionFunction traceFolds a = f.val) :
    compose partitionFunction traceFolds X.obj X.obj Y.obj a w.ket = a := by
  apply regularL_injective partitionFunction traceFolds cylinders
  rw [regularL_compose, w.eq, ha]
  exact funext fun A => ContinuousLinearMap.ext (f.property.2.2 A)

include cylinders in
/-- The target witness acts as a left identity on every represented incoming arrow. -/
theorem support_in (g : Y ⟶ X) (a : bordisms.HSHom partitionFunction Y.obj X.obj)
    (ha : regularL partitionFunction traceFolds a = g.val) :
    compose partitionFunction traceFolds Y.obj X.obj X.obj w.ket a = a := by
  apply regularL_injective partitionFunction traceFolds cylinders
  rw [regularL_compose, w.eq, ha]
  exact funext fun A => ContinuousLinearMap.ext (g.property.2.1 A)

include cylinders in
theorem idem : compose partitionFunction traceFolds X.obj X.obj X.obj w.ket w.ket = w.ket :=
  w.support_out cylinders (𝟙 X) w.ket w.eq

include cylinders in
theorem fix : X.projector X.obj w.ket = w.ket := by
  rw [← w.eq]
  exact w.idem cylinders

/-- A representative constructed at the source of an arrow. -/
def outKet (f : X ⟶ Y) : bordisms.HSHom partitionFunction X.obj Y.obj := f.val X.obj w.ket

theorem outKet_regular (f : X ⟶ Y) : regularL partitionFunction traceFolds (w.outKet f) = f.val :=
  regularL_apply_source f w.ket w.eq

/-- A representative constructed at the target using the adjoint arrow. -/
def inKet (g : Y ⟶ X) : bordisms.HSHom partitionFunction Y.obj X.obj :=
  bordisms.dagger partitionFunction (w.outKet (imageDagger partitionFunction traceFolds g))

theorem inKet_regular (g : Y ⟶ X) : regularL partitionFunction traceFolds (w.inKet g) = g.val := by
  funext A
  change compose partitionFunction traceFolds A Y.obj X.obj (bordisms.dagger partitionFunction (w.outKet
    (imageDagger partitionFunction traceFolds g))) = _
  rw [← compose_adjoint]
  change (regularL partitionFunction traceFolds (w.outKet (imageDagger partitionFunction traceFolds g))
    A).adjoint = g.val A
  rw [w.outKet_regular, imageDagger_apply, ContinuousLinearMap.adjoint_adjoint]

include cylinders in
theorem outKet_compose_ket (f : X ⟶ Y) :
    compose partitionFunction traceFolds X.obj X.obj Y.obj (w.outKet f) w.ket = w.outKet f :=
  w.support_out cylinders f _ (w.outKet_regular f)

include cylinders in
theorem ket_compose_inKet (g : Y ⟶ X) :
    compose partitionFunction traceFolds Y.obj X.obj X.obj w.ket (w.inKet g) = w.inKet g :=
  w.support_in cylinders g _ (w.inKet_regular g)

include cylinders in
/-- When both endpoints are represented the two constructions coincide. -/
theorem outKet_eq_inKet (u : Y.HSProjector) (f : X ⟶ Y) : w.outKet f = u.inKet f :=
  regularL_injective partitionFunction traceFolds cylinders ((w.outKet_regular f).trans (u.inKet_regular f).symm)

end HSProjector
end Wormholes.TracePairingData.ProjectorImage
