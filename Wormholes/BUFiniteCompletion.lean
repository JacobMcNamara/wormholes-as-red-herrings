module

public import WStar.FullComparison
public import Wormholes.BUFiniteNormal
public import Wormholes.BUCategoryTensor

/-!
# Extending functors from 𝒞_BU^fd to 𝒞_BU

A complex-linear †-functor from 𝒞_BU^fd to a Cauchy complete W*-category
𝒟 has a normal extension to 𝒞_BU, unique up to a unique unitary natural
isomorphism compatible with restriction. For a unitary symmetric
monoidal functor, the extension and the comparison respect the tensor
product. Here we also use separate normality of the tensor product in
𝒟 and its compatibility with †.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace Wormholes.TracePairingData.CBU

open scoped CBU WStar.FullSubcategory

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

theorem finite_tensorAction :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    (finitePresentation.{w} cylinders partitionFunction traceFolds).TensorAction :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  WStar.FullSubcategory.tensorAction (finiteObjects cylinders)
    (tensorAction symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws)

variable {E : Type*} [Category* E] [Preadditive E] [Linear ℂ E]
  [DaggerCategory E] [DaggerPreadditive E] [DaggerLinear ℂ E]
  [∀ X Y : E, Norm (X ⟶ Y)] [CStarCategory E]
  (targetStructure : WStar.Presentation E) (F : CBUfd.{w} cylinders partitionFunction traceFolds ⥤ E)
  [F.Additive] [F.Linear ℂ] [F.PreservesDagger]

/-- Universal extension for linear dagger functors on the finite part. -/
theorem finite_universal (c : WStar.IsCauchyComplete.{max v r w} E) :
    ∃ B : WStar.Extension presentation targetStructure (finiteObjects cylinders).ι F,
      ∀ N : WStar.Extension presentation targetStructure (finiteObjects cylinders).ι F,
      ∃! e : B.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧
        ∀ X, B.restriction.hom.app X ≫ e.hom.app X.obj = N.restriction.hom.app X :=
  WStar.FullSubcategory.universal (finite_generates cylinders) (CBUfd.normal targetStructure F) c

variable [MonoidalCategory E] [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]

/-- The extension theorem with the geometric tensor and the full
subcategory of finite-dimensional, equivalently dualizable, objects. -/
theorem finite_universal_symmetric (c : WStar.IsCauchyComplete.{max v r w} E)
    (t : targetStructure.TensorAction) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI : SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    ∀ [F.Braided], IsUnitary (ε F) → (∀ X Y, IsUnitary (μ F X Y)) →
      ∃ B : WStar.FullSubcategory.BraidedExtension presentation targetStructure (finiteObjects cylinders) F,
        ∀ N : WStar.FullSubcategory.BraidedExtension presentation targetStructure (finiteObjects cylinders) F,
        ∃! e : B.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
          ∀ X, B.restriction.hom.app X ≫ e.hom.app X.obj = N.restriction.hom.app X :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    symmetric symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidalPreadditive symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI : MonoidalLinear ℂ (CBU.{w} bordisms partitionFunction traceFolds) := monoidalLinear symmetricLaws
    boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  fun hu hm => WStar.FullSubcategory.universal_braided (finite_generates cylinders)
    (tensorAction symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws) t (CBUfd.normal
      targetStructure F) hu hm c

end Wormholes.TracePairingData.CBU
