module

public import Wormholes.BUPivotalIsos
public import Wormholes.BUCompletedTwistBoundary

/-!
# Extending the double comparisons beyond the rigid subcategory

A natural map from the identity to double conjugation is determined by
its finite components. The geometric comparison extends the map from
the dagger pairing. Composing with the previously determined parity gives
the unique extension of the map from the symmetric pairing. Both satisfy
the bar coherence identity. No dual of an arbitrary object is required.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 26000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws


variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "conjugationFunctor" => barFunctor symmetricLaws boundaryGeometry.unitorLaws ⋙ barFunctor symmetricLaws
  boundaryGeometry.unitorLaws

private theorem natural_ext {K : Type*} [Category* K] (J : ObjectProperty K)
    (he : ∀ {X Y : K} {f g : X ⟶ Y}, (∀ {V : K}, J V → ∀ v : V ⟶ X, v ≫ f = v ≫ g) → f = g)
    {T : K ⥤ K} (p q : 𝟭 K ⟶ T)
    (h : ∀ A : J.FullSubcategory, p.app A.obj = q.app A.obj) : p = q := by
  apply NatTrans.ext
  funext X
  apply he
  intro V hv f
  have hp := p.naturality f
  have hq := q.naturality f
  rw [Functor.id_map] at hp hq
  exact hp.trans ((congrArg (fun v => v ≫ T.map f) (h ⟨V, hv⟩)).trans hq.symm)

theorem natural_ext_finite (cylinders : bordisms.CylinderSemigroup) {T : CBU.{w} bordisms partitionFunction
    traceFolds ⥤ CBU.{w} bordisms partitionFunction traceFolds}
    (p q : 𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ⟶ T)
    (h : ∀ A : CBUfd.{w} cylinders partitionFunction traceFolds, p.app A.obj = q.app A.obj) : p = q :=
  natural_ext (finiteObjects cylinders) (fun h => finite_source_ext cylinders h) p q h

theorem geometricBarSquare_unique
    (p : 𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ⟶ conjugationFunctor)
    (h : ∀ A : CBUfd.{w} cylinders partitionFunction traceFolds, p.app A.obj =
      (daggerPivotal symmetricLaws boundaryGeometry A).hom.hom) :
    p = (geometricBarSquare symmetricLaws boundaryGeometry.unitorLaws).hom :=
  natural_ext_finite cylinders _ _ (fun A => (h A).trans (daggerPivotal_geometric symmetricLaws
    boundaryGeometry A))

def symmetricBarSquare : 𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ≅ conjugationFunctor :=
  completedTwistIso symmetricLaws boundaryGeometry sectors ≪≫ geometricBarSquare symmetricLaws
    boundaryGeometry.unitorLaws

theorem symmetricBarSquare_app (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (symmetricBarSquare symmetricLaws boundaryGeometry sectors).hom.app X = completedTwist symmetricLaws
      boundaryGeometry sectors X ≫ daggerComparison X := rfl

theorem symmetricBarSquare_finite (A : CBUfd.{w} cylinders partitionFunction traceFolds) :
    (symmetricBarSquare symmetricLaws boundaryGeometry sectors).hom.app A.obj =
      (symmetricPivotal symmetricLaws boundaryGeometry A).hom.hom := by
  have he := congrArg (fun e => e.hom.hom) (symmetricPivotalIso_app symmetricLaws boundaryGeometry A)
  exact (congrArg₂ (fun f g => f ≫ g) (completedTwistIso_restrict symmetricLaws boundaryGeometry sectors A)
    (daggerPivotal_geometric symmetricLaws boundaryGeometry A).symm).trans he

theorem symmetricBarSquare_unique
    (p : 𝟭 (CBU.{w} bordisms partitionFunction traceFolds) ⟶ conjugationFunctor)
    (h : ∀ A : CBUfd.{w} cylinders partitionFunction traceFolds, p.app A.obj =
      (symmetricPivotal symmetricLaws boundaryGeometry A).hom.hom) :
    p = (symmetricBarSquare symmetricLaws boundaryGeometry sectors).hom :=
  natural_ext_finite cylinders _ _ (fun A => (h A).trans (symmetricBarSquare_finite symmetricLaws
    boundaryGeometry sectors A).symm)

/-- Supported arrow of the uniquely extended comparison. -/
def symmetricBarComponent (X : CBU.{w} bordisms partitionFunction traceFolds) : X ⟶
    conjugateObj (conjugateObj X) :=
  completedTwist symmetricLaws boundaryGeometry sectors X ≫ daggerComparison X

theorem symmetricBarComponent_eq (X : CBU.{w} bordisms partitionFunction traceFolds) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors X =
      (symmetricBarSquare symmetricLaws boundaryGeometry sectors).hom.app X := rfl

attribute [local irreducible] completedTwist symmetricBarSquare

theorem symmetricBarSquare_coherent (X : CBU.{w} bordisms partitionFunction traceFolds) :
    conjugateMap (symmetricBarComponent symmetricLaws boundaryGeometry sectors X) =
      symmetricBarComponent symmetricLaws boundaryGeometry sectors (conjugateObj X) := by
  rw [symmetricBarComponent, symmetricBarComponent, barMap_comp,
    completedTwist_bar, geometricBarSquare_coherent symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry]

theorem symmetricBarSquare_unitary (X : CBU.{w} bordisms partitionFunction traceFolds) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors X ≫ dagger (symmetricBarComponent
      symmetricLaws boundaryGeometry sectors X) = 𝟙 X := by
  rw [symmetricBarComponent, dagger_comp, Category.assoc,
    ← Category.assoc (daggerComparison X), geometricBarSquare_unitary, Category.id_comp,
    completedTwist_self, completedTwist_square]

theorem symmetricBarSquare_ratio (X : CBU.{w} bordisms partitionFunction traceFolds) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors X ≫ dagger (daggerComparison X) =
      completedTwist symmetricLaws boundaryGeometry sectors X := by
  rw [symmetricBarComponent, Category.assoc, geometricBarSquare_unitary, Category.comp_id]

private theorem component_of_eq (X : CBU.{w} bordisms partitionFunction traceFolds) (v : X ⟶ X)
    (h : completedTwist symmetricLaws boundaryGeometry sectors X = v) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors X = v ≫ daggerComparison X := by
  rw [symmetricBarComponent, h]

theorem symmetricBarSquare_embedding (A : Obj) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors (embedding.{w}.obj (⟨A⟩ :
      CBUvN bordisms partitionFunction traceFolds)) =
      embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
        (boundaryOps.twist A)) ≫
        daggerComparison (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)) :=
  component_of_eq symmetricLaws boundaryGeometry sectors _ _ (completedTwist_embedding symmetricLaws
    boundaryGeometry sectors A)

end Wormholes.TracePairingData.CBU
