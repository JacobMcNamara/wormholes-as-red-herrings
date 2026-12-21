module

public import Wormholes.SwapExpansion
public import Wormholes.AssociativityEquations

/-!
# Resolving an associator through the opposite parenthesization
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

private theorem decomposition_iso_component_sum {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (T : sectors.SectorDecomposition Y) (V : sectors.SectorDecomposition X) (e : X ≅ Y) (q : T.Index) :
    (∑ p : V.Index, T.incl q ≫ e.inv ≫ V.retr p ≫ V.incl p ≫ e.hom) = T.incl q := by
  have h := congrArg (fun f => f ≫ e.hom) (decomposition_component_sum sectors T V e.inv q)
  simpa only [Preadditive.sum_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

private theorem decomposition_iso_component_zero {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (T : sectors.SectorDecomposition Y) (V : sectors.SectorDecomposition X) (e : X ≅ Y) (q : T.Index)
      (p : V.Index)
    (hne : T.sectorIndex q ≠ V.sectorIndex p) :
    T.incl q ≫ e.inv ≫ V.retr p ≫ V.incl p ≫ e.hom = 0 := by
  have h := congrArg (fun f => f ≫ e.hom) (decomposition_component_zero sectors T V e.inv q p hne)
  simpa only [Category.assoc, Limits.zero_comp] using h

private theorem decomposition_iso_component_eq {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (T : sectors.SectorDecomposition Y) (V : sectors.SectorDecomposition X) (e : X ≅ Y)
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom) (q : T.Index) (p : V.Index)
    (h : T.sectorIndex q = V.sectorIndex p) :
    T.incl q ≫ e.inv ≫ V.retr p ≫ V.incl p ≫ e.hom =
      star (V.matrix cylinders T e.hom q p) •
        (eqToHom (congrArg sectors.rep h) ≫ V.incl p ≫ e.hom) := by
  have hcoeff : sectors.scalar cylinders (T.incl q ≫ e.inv ≫ V.retr p) =
      star (V.matrix cylinders T e.hom q p) := by
    change T.matrix cylinders V e.inv p q = star (V.matrix cylinders T e.hom q p)
    rw [he, V.matrix_dagger]
    rfl
  have hc := congrArg (fun f => f ≫ e.hom) (decomposition_component_eq (cylinders :=
    cylinders) sectors T V e.inv q p h)
  rw [hcoeff] at hc
  simpa only [Category.assoc, Linear.smul_comp] using hc

/-- Resolve the inverse associator through one left occurrence, then
apply the associator to this component to restore the right parenthesization. -/
def assocComponent (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k)
    (p : symmetricLaws.LeftPaths sectors i j k) :
    sectors.rep (symmetricLaws.rightLabel sectors i j k q) ⟶ symmetricLaws.prod (sectors.rep i)
      (symmetricLaws.pairObj sectors j k) :=
  (symmetricLaws.rightDecomposition sectors i j k).incl q ≫ (symmetricLaws.assocSector sectors i j k).inv ≫
    (symmetricLaws.leftDecomposition sectors i j k).retr p ≫ (symmetricLaws.leftDecomposition sectors i j
      k).incl p ≫
      (symmetricLaws.assocSector sectors i j k).hom

/-- The components recover the original right occurrence. -/
theorem assocComponent_sum (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k) :
    (∑ p, symmetricLaws.assocComponent sectors i j k q p) = (symmetricLaws.rightDecomposition sectors i j
      k).incl q :=
  decomposition_iso_component_sum sectors (symmetricLaws.rightDecomposition sectors i j k)
    (symmetricLaws.leftDecomposition sectors i j k)
    (symmetricLaws.assocSector sectors i j k) q

/-- Components between different representative labels vanish. -/
theorem assocComponent_zero (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k)
    (p : symmetricLaws.LeftPaths sectors i j k) (hne : symmetricLaws.rightLabel sectors i j k q ≠
      symmetricLaws.leftLabel sectors i j k p) :
    symmetricLaws.assocComponent sectors i j k q p = 0 :=
  decomposition_iso_component_zero sectors (symmetricLaws.rightDecomposition sectors i j k)
    (symmetricLaws.leftDecomposition sectors i j k)
    (symmetricLaws.assocSector sectors i j k) q p hne

/-- The reverse associator has the conjugate coefficient of its forward matrix. -/
theorem assocComponent_eq (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k)
    (p : symmetricLaws.LeftPaths sectors i j k) (h : symmetricLaws.rightLabel sectors i j k q =
      symmetricLaws.leftLabel sectors i j k p) :
    symmetricLaws.assocComponent sectors i j k q p = star (symmetricLaws.assocMatrix sectors i j k q p) •
      (eqToHom (congrArg sectors.rep h) ≫ (symmetricLaws.leftDecomposition sectors i j k).incl p ≫
        (symmetricLaws.assocSector sectors i j k).hom) :=
  decomposition_iso_component_eq sectors (symmetricLaws.rightDecomposition sectors i j k)
    (symmetricLaws.leftDecomposition sectors i j k)
    (symmetricLaws.assocSector sectors i j k) (symmetricLaws.assocSector_unitary sectors i j k) q p h

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
