module

public import Wormholes.BUFiniteTwistLaws
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The monoidal parity involution on the finite subcategory

Both orientations of the ratio give the same natural automorphism of
the identity functor. Its components are self-adjoint unitaries.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 23000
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


local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws
attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint barMap

attribute [local irreducible] finiteTwist

section

variable {K : Type*} [Category* K] (J : ObjectProperty K)
  (m : ∀ {X : K}, J X → (X ⟶ X))
  (ms : ∀ {X : K} (h : J X), m h ≫ m h = 𝟙 X)
  (mn : ∀ {X Y : K} (hx : J X) (hy : J Y) (f : X ⟶ Y), f ≫ m hy = m hx ≫ f)

/-- A natural involution on the chosen objects lifts to their full subcategory. -/
def liftSign : 𝟭 J.FullSubcategory ≅ 𝟭 J.FullSubcategory :=
  NatIso.ofComponents (fun X =>
    { hom := ObjectProperty.homMk (m X.property)
      inv := ObjectProperty.homMk (m X.property)
      hom_inv_id := ObjectProperty.hom_ext _ (ms X.property)
      inv_hom_id := ObjectProperty.hom_ext _ (ms X.property) })
    (fun {X Y} f => ObjectProperty.hom_ext _ (mn X.property Y.property f.hom))

private theorem liftSign_monoidal [MonoidalCategory K] [J.IsMonoidal]
    (hu : ∀ h : J (𝟙_ K), m h = 𝟙 _)
    (ht : ∀ {X Y : K} (hx : J X) (hy : J Y) (h : J (X ⊗ Y)),
      m h = (m hx ⊗ₘ m hy)) :
    (liftSign J m ms mn).hom.IsMonoidal := by
  constructor
  · change 𝟙 _ ≫ _ = 𝟙 _
    rw [Category.id_comp]
    exact ObjectProperty.hom_ext _ (hu _)
  · intro X Y
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact ObjectProperty.hom_ext _ (ht X.property Y.property _)

end

def finiteTwistIso : 𝟭 (CBUfd.{w} cylinders partitionFunction traceFolds) ≅ 𝟭 (CBUfd.{w} cylinders
    partitionFunction traceFolds) :=
  liftSign (finiteObjects cylinders) (fun h => finiteTwist symmetricLaws boundaryGeometry h) (fun h =>
    finiteTwist_square symmetricLaws boundaryGeometry h)
    (fun a b f => finiteTwist_natural symmetricLaws boundaryGeometry a b f)

theorem finiteTwistIso_monoidal :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    (finiteTwistIso.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).hom.IsMonoidal := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact liftSign_monoidal (finiteObjects cylinders) (fun h => finiteTwist symmetricLaws boundaryGeometry h)
    (fun h => finiteTwist_square symmetricLaws boundaryGeometry h) (fun a b f =>
      finiteTwist_natural symmetricLaws boundaryGeometry a b f)
    (fun _ => finiteTwist_unit symmetricLaws boundaryGeometry partitionFunction traceFolds) (fun a b _ =>
      finiteTwist_tensor symmetricLaws boundaryGeometry a b)

theorem finiteTwistIso_hom (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    ((finiteTwistIso symmetricLaws boundaryGeometry).hom.app X).hom =
      finiteTwist symmetricLaws boundaryGeometry X.property := rfl

theorem finiteTwistIso_unitary (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (finiteTwistIso symmetricLaws boundaryGeometry).inv.app X = finiteDagger ((finiteTwistIso symmetricLaws
      boundaryGeometry).hom.app X) := by
  exact ObjectProperty.hom_ext _ (finiteTwist_self symmetricLaws boundaryGeometry X.property).symm

private theorem comparison_inverse {A B : CBU.{w} bordisms partitionFunction traceFolds} (e : A ≅ B)
    (f : A ⟶ B) (he : e.hom = f) (hu : f ≫ dagger f = 𝟙 A) : e.inv = dagger f := by
  apply (cancel_epi e.hom).mp
  rw [Iso.hom_inv_id, he, hu]

theorem daggerPivotal_inv (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (daggerPivotal symmetricLaws boundaryGeometry X).inv.hom = dagger (daggerComparison X.obj) :=
  comparison_inverse ((finiteObjects cylinders).ι.mapIso (daggerPivotal symmetricLaws boundaryGeometry X))
    _ (daggerPivotal_geometric symmetricLaws boundaryGeometry X) (geometricBarSquare_unitary symmetricLaws
      boundaryGeometry.unitorLaws X.obj)

attribute [local semireducible] finiteTwist

private theorem pivot_raw {V : CBU.{w} bordisms partitionFunction traceFolds}
    (hv : IsFiniteDimensional cylinders V) :
    (symmetricPivotal symmetricLaws boundaryGeometry (⟨V, hv⟩ : CBUfd.{w} cylinders partitionFunction
      traceFolds)).hom.hom =
      symmetricDouble symmetricLaws boundaryGeometry hv := rfl

private theorem full_induction {K : Type*} [Category* K] (J : ObjectProperty K)
    (p : J.FullSubcategory → Prop)
    (h : ∀ (X : K) (hx : J X), p ⟨X, hx⟩) (A : J.FullSubcategory) : p A :=
  h A.obj A.property

private theorem pivot_hom (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (symmetricPivotal symmetricLaws boundaryGeometry X).hom.hom = symmetricDouble symmetricLaws
      boundaryGeometry X.property := by
  exact full_induction (finiteObjects.{w} (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) cylinders) (fun T =>
    (symmetricPivotal symmetricLaws boundaryGeometry T).hom.hom = symmetricDouble symmetricLaws
      boundaryGeometry T.property)
    (fun _ hv => pivot_raw symmetricLaws boundaryGeometry hv) X

private theorem ratio_eq (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    finiteTwist symmetricLaws boundaryGeometry X.property = symmetricDouble symmetricLaws boundaryGeometry
      X.property ≫ dagger (daggerComparison X.obj) := rfl

theorem finiteTwist_ratio (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (finiteTwistIso symmetricLaws boundaryGeometry).app X = symmetricPivotal symmetricLaws boundaryGeometry
      X ≪≫ (daggerPivotal symmetricLaws boundaryGeometry X).symm := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  change finiteTwist symmetricLaws boundaryGeometry X.property =
    (symmetricPivotal symmetricLaws boundaryGeometry X).hom.hom ≫
      (daggerPivotal symmetricLaws boundaryGeometry X).inv.hom
  exact (ratio_eq symmetricLaws boundaryGeometry X).trans (congrArg₂ (fun a b => a ≫ b)
    (pivot_hom symmetricLaws boundaryGeometry X).symm (daggerPivotal_inv symmetricLaws boundaryGeometry X).symm)

theorem finiteTwist_ratio_reverse (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (finiteTwistIso symmetricLaws boundaryGeometry).app X = daggerPivotal symmetricLaws boundaryGeometry X ≪≫
      (symmetricPivotal symmetricLaws boundaryGeometry X).symm :=
  congrArg Iso.symm (finiteTwist_ratio symmetricLaws boundaryGeometry X)

end Wormholes.TracePairingData.CBU
