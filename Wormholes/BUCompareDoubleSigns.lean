module

public import Wormholes.BUCompletedDoubleComparison

/-!
# Exactly when the two double identifications coincide

Test the twist on the multiplicities of all sectors. For an original
boundary the same test is equivalent to triviality of the geometric
twist in the regular double commutant.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 24000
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


local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws


variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


attribute [local irreducible] completedTwist

theorem symmetricBar_eq_geometric_iff (X : CBU.{w} bordisms partitionFunction traceFolds) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors X = daggerComparison X ↔
      completedTwist symmetricLaws boundaryGeometry sectors X = 𝟙 X := by
  constructor
  · intro h
    rw [← symmetricBarSquare_ratio symmetricLaws boundaryGeometry sectors X, h, geometricBarSquare_unitary]
  · intro h
    rw [symmetricBarComponent, h, Category.id_comp]

attribute [local semireducible] CBU.instCategory

private theorem sign_eq {s : ℂ} (f : X ⟶ Y) (hf : f ≠ 0) (h : s • f = f) : s = 1 :=
  smul_left_injective ℂ hf (h.trans (one_smul ℂ f).symm)

theorem symmetricBar_eq_geometric_iff_sectors (X : CBU.{w} bordisms partitionFunction traceFolds) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors X = daggerComparison X ↔
      ∀ i : sectors.Index, ∀ v : sector sectors i ⟶ X, v ≠ 0 →
        symmetricLaws.parityOf boundaryGeometry.twistLaws (sectors.rep i) (sectors.minimal i) = 1 := by
  rw [symmetricBar_eq_geometric_iff]
  constructor
  · intro h i v hv
    apply sign_eq v hv
    rw [← completedTwist_apply symmetricLaws boundaryGeometry sectors i v, h, Category.comp_id]
  · intro h
    apply sector_hom_ext sectors cylinders
    intro i v
    rw [completedTwist_apply symmetricLaws boundaryGeometry sectors i v, Category.comp_id]
    by_cases hv : v = 0
    · rw [hv, smul_zero]
    · rw [h i v hv, one_smul]

private theorem faith {K D : Type*} [Category* K] [Category* D] (T : K ⥤ D)
    [T.Faithful] {X : K} (v : X ⟶ X) (g : T.obj X ⟶ T.obj X) (h : g = T.map v) :
    g = 𝟙 _ ↔ v = 𝟙 _ := by
  rw [h, ← T.map_id]
  exact ⟨fun h => T.map_injective h, congrArg (fun f => T.map f)⟩

attribute [local irreducible] CBU.instCategory embedding

theorem symmetricBar_eq_geometric_iff_boundary (A : Obj) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors (embedding.{w}.obj (⟨A⟩ :
      CBUvN bordisms partitionFunction traceFolds)) =
      daggerComparison (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)) ↔
    symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
      (boundaryOps.twist A) = 𝟙 _ :=
    (symmetricBar_eq_geometric_iff symmetricLaws boundaryGeometry sectors (embedding.{w}.obj (⟨A⟩ :
      CBUvN bordisms partitionFunction traceFolds))).trans
      (faith embedding.{w} (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds (boundaryOps.twist A))
        (completedTwist symmetricLaws boundaryGeometry sectors (embedding.{w}.obj (⟨A⟩ :
          CBUvN bordisms partitionFunction traceFolds)))
        (completedTwist_embedding symmetricLaws boundaryGeometry sectors A))

end Wormholes.TracePairingData.CBU
