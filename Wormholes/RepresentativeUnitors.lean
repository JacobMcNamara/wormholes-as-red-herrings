module

public import Wormholes.FusionIsos
public import Wormholes.RestrictedNaturality
public import Wormholes.ProjectionTriangles

/-!
# Unit insertions using the chosen representative of the tensor unit

Transport the source unitors along the chosen unitary from the empty
projection to its simple representative. Naturality and the three source
triangle identities survive this transport.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (unitorLaws : boundaryOps.UnitorLaws) {X Y : ProjectorImage bordisms partitionFunction traceFolds}

/-- Insert the chosen unit representative on the left. -/
def leftInsert (x : X.HSProjector) : X ⟶ symmetricLaws.prod (sectors.rep (sectors.unitIndex spatial)) X :=
  (symmetricLaws.unitLIso x unitorLaws).hom ≫ symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom
    partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing
    (sectors.unitIso spatial).symm.hom (𝟙 X)

/-- Insert the chosen unit representative on the right. -/
def rightInsert (x : X.HSProjector) : X ⟶ symmetricLaws.prod X (sectors.rep (sectors.unitIndex spatial)) :=
  (symmetricLaws.unitRIso x unitorLaws).hom ≫ symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom
    partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing
    (𝟙 X) (sectors.unitIso spatial).symm.hom

@[simp]
theorem leftInsert_rep (i : sectors.Index) :
    symmetricLaws.leftInsert sectors unitorLaws ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) =
      (symmetricLaws.unitLSector sectors unitorLaws i).hom := rfl

@[simp]
theorem rightInsert_rep (i : sectors.Index) :
    symmetricLaws.rightInsert sectors unitorLaws ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) =
      (symmetricLaws.unitRSector sectors unitorLaws i).hom := rfl

/-- The representative left unit insertion is natural in every supported arrow. -/
theorem leftInsert_natural (x : X.HSProjector) (y : Y.HSProjector) (f : X ⟶ Y) :
    f ≫ symmetricLaws.leftInsert sectors unitorLaws y = symmetricLaws.leftInsert sectors unitorLaws x ≫
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (𝟙 (sectors.rep (sectors.unitIndex spatial))) f := by
  simp only [leftInsert, ← Category.assoc]
  rw [symmetricLaws.unitLIso_natural unitorLaws x y f]
  simp only [Category.assoc]
  congr 1
  rw [← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- The representative right unit insertion is natural in every supported arrow. -/
theorem rightInsert_natural (x : X.HSProjector) (y : Y.HSProjector) (f : X ⟶ Y) :
    f ≫ symmetricLaws.rightInsert sectors unitorLaws y = symmetricLaws.rightInsert sectors unitorLaws x ≫
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing f (𝟙 (sectors.rep (sectors.unitIndex spatial))) := by
  simp only [rightInsert, ← Category.assoc]
  rw [symmetricLaws.unitRIso_natural unitorLaws x y f]
  simp only [Category.assoc]
  congr 1
  rw [← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- Left insertion commutes with tensoring and reassociation, assuming
the corresponding identity of source boundary identifications. -/
theorem leftInsert_tensor
    (h : ∀ A B, boundaryOps.comp (boundaryOps.assoc spatial.empty A B) (boundaryOps.pair (boundaryOps.unitL A)
      (boundaryOps.ident B)) =
      boundaryOps.unitL (disjointUnion.obj A B)) (x : X.HSProjector) (y : Y.HSProjector) :
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing (symmetricLaws.leftInsert sectors unitorLaws x) (𝟙 Y) ≫
      (symmetricLaws.assocIso ((sectors.rep (sectors.unitIndex spatial)).hsProjector cylinders
        (sectors.minimal _)) x y).hom =
        symmetricLaws.leftInsert sectors unitorLaws (symmetricLaws.prodHSProjector x y) := by
  have hsplit :
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (symmetricLaws.leftInsert sectors unitorLaws x) (𝟙 Y) =
        symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing (symmetricLaws.unitLIso x unitorLaws).hom (𝟙 Y) ≫
          symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
            symmetricLaws.coherent.gluing
            (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
              symmetricLaws.coherent.gluing
              (sectors.unitIso spatial).symm.hom (𝟙 X)) (𝟙 Y) := by
    simpa only [leftInsert, Category.id_comp] using
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing
        (symmetricLaws.unitLIso x unitorLaws).hom (𝟙 Y)
        (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing
          (sectors.unitIso spatial).symm.hom (𝟙 X)) (𝟙 Y)
  have hn := symmetricLaws.assocIso_natural (ProjectorImage.emptyHSProjector partitionFunction traceFolds
    spatial) x y
    ((sectors.rep (sectors.unitIndex spatial)).hsProjector cylinders (sectors.minimal _)) x y
    (sectors.unitIso spatial).symm.hom (𝟙 X) (𝟙 Y)
  simp only [TensorData.PartialComposition.tensorHom_id] at hn
  rw [hsplit, Category.assoc, hn, ← Category.assoc, symmetricLaws.triangle_left unitorLaws h x y]
  rfl

/-- The two representative insertions between adjacent factors agree
after reassociation, assuming the source middle triangle identity. -/
theorem middleInsert_tensor
    (h : ∀ A B, boundaryOps.comp (boundaryOps.assoc A spatial.empty B) (boundaryOps.pair (boundaryOps.unitR A)
      (boundaryOps.ident B)) =
      boundaryOps.pair (boundaryOps.ident A) (boundaryOps.unitL B)) (x : X.HSProjector) (y : Y.HSProjector) :
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing (symmetricLaws.rightInsert sectors unitorLaws x) (𝟙 Y) ≫
      (symmetricLaws.assocIso x ((sectors.rep (sectors.unitIndex spatial)).hsProjector cylinders
        (sectors.minimal _)) y).hom =
        symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing (𝟙 X) (symmetricLaws.leftInsert sectors unitorLaws y) := by
  have hsplit :
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (symmetricLaws.rightInsert sectors unitorLaws x) (𝟙 Y) =
        symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing (symmetricLaws.unitRIso x unitorLaws).hom (𝟙 Y) ≫
          symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
            symmetricLaws.coherent.gluing
            (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
              symmetricLaws.coherent.gluing
              (𝟙 X) (sectors.unitIso spatial).symm.hom) (𝟙 Y) := by
    simpa only [rightInsert, Category.id_comp] using
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing
        (symmetricLaws.unitRIso x unitorLaws).hom (𝟙 Y)
        (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing
          (𝟙 X) (sectors.unitIso spatial).symm.hom) (𝟙 Y)
  have hn := symmetricLaws.assocIso_natural x (ProjectorImage.emptyHSProjector partitionFunction traceFolds
    spatial) y
    x ((sectors.rep (sectors.unitIndex spatial)).hsProjector cylinders (sectors.minimal _)) y
    (𝟙 X) (sectors.unitIso spatial).symm.hom (𝟙 Y)
  rw [hsplit, Category.assoc, hn, ← Category.assoc, symmetricLaws.triangle_middle unitorLaws h x y,
    ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, Category.id_comp]
  rfl

/-- Right insertion into a product agrees with insertion into its second
factor after reassociation, assuming the source right triangle identity. -/
theorem rightInsert_tensor
    (h : ∀ A B, boundaryOps.comp (boundaryOps.assoc A B spatial.empty)
      (boundaryOps.unitR (disjointUnion.obj A B)) =
      boundaryOps.pair (boundaryOps.ident A) (boundaryOps.unitR B)) (x : X.HSProjector) (y : Y.HSProjector) :
    symmetricLaws.rightInsert sectors unitorLaws (symmetricLaws.prodHSProjector x y) ≫
      (symmetricLaws.assocIso x y ((sectors.rep (sectors.unitIndex spatial)).hsProjector cylinders
        (sectors.minimal _))).hom =
        symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing (𝟙 X) (symmetricLaws.rightInsert sectors unitorLaws y) := by
  have hn := symmetricLaws.assocIso_natural x y (ProjectorImage.emptyHSProjector partitionFunction traceFolds
    spatial)
    x y ((sectors.rep (sectors.unitIndex spatial)).hsProjector cylinders (sectors.minimal _))
    (𝟙 X) (𝟙 Y) (sectors.unitIso spatial).symm.hom
  simp only [TensorData.PartialComposition.tensorHom_id] at hn
  rw [rightInsert, Category.assoc, hn, ← Category.assoc, symmetricLaws.triangle_right unitorLaws h x y,
    ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, Category.id_comp]
  rfl

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
