module

public import WStar.FiniteNormal
public import Wormholes.BUFiniteGeneration
public import Wormholes.BUImageEmbedding
public import Wormholes.Schur

/-!
# Automatic normality of functors on finite objects

Finite trace implies a finite sector resolution. Schur's lemma on the
images of minimal projectors then gives finite-dimensional spaces of arrows between
any two finite objects. Thus a linear functor on this full subcategory
is normal without a continuity hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

open scoped CBU WStar.FullSubcategory

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {cylinders :
    bordisms.CylinderSemigroup}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000

attribute [local irreducible] CBU.instCategory in

theorem IsFiniteDimensional.hom_finite (hx : IsFiniteDimensional cylinders X)
    (hy : IsFiniteDimensional cylinders Y) : FiniteDimensional ℂ (X ⟶ Y) := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e⟩ := atomic cylinders Y
  let := (finiteDimensional_iff cylinders d).mp hx
  let := (finiteDimensional_iff cylinders e).mp hy
  apply d.isOrthogonalSum.finiteDimensional_hom e.isOrthogonalSum
  intro i j
  let := ProjectorImage.sector_hom_finite cylinders i.val.minimal j.val.minimal
  let U := imageHomEquiv.{w} i.val.obj j.val.obj
  exact FiniteDimensional.of_surjective U.toLinearEquiv.toLinearMap U.surjective

private theorem finite_subcategory_hom {K : Type*} [Category* K] [Preadditive K] [Linear ℂ K]
    {A : ObjectProperty K} {X Y : A.FullSubcategory}
    (h : FiniteDimensional ℂ (X.obj ⟶ Y.obj)) : FiniteDimensional ℂ (X ⟶ Y) := by
  let : FiniteDimensional ℂ (A.ι.obj X ⟶ A.ι.obj Y) := h
  exact FiniteDimensional.of_injective (A.ι.mapLinearMap ℂ) A.ι.map_injective

theorem CBUfd.hom_finite (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) : FiniteDimensional ℂ (X ⟶
    Y) :=
  finite_subcategory_hom (IsFiniteDimensional.hom_finite (cylinders := cylinders)
    (X := X.obj) (Y := Y.obj) X.property Y.property)

theorem CBUfd.normal {E : Type*} [Category* E] [Preadditive E] [Linear ℂ E]
    [∀ X Y : E, Norm (X ⟶ Y)] (targetStructure : WStar.Presentation E)
    (F : CBUfd.{w} cylinders partitionFunction traceFolds ⥤ E) [F.Additive] [F.Linear ℂ] :
    (finitePresentation.{w} cylinders partitionFunction traceFolds).Normal targetStructure F :=
  (finitePresentation cylinders partitionFunction traceFolds).normal_of_finite targetStructure F hom_finite

end Wormholes.TracePairingData.CBU
