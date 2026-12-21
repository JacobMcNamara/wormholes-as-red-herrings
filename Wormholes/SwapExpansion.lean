module

public import Wormholes.SwapInverse

/-!
# Resolving the reverse swap into scalar components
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

theorem decomposition_component_sum {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (T : sectors.SectorDecomposition X) (V : sectors.SectorDecomposition Y) (f : X ⟶ Y) (q : T.Index) :
    (∑ p : V.Index, T.incl q ≫ f ≫ V.retr p ≫ V.incl p) = T.incl q ≫ f := by
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, V.total_id, Category.comp_id]

theorem decomposition_component_zero {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (T : sectors.SectorDecomposition X) (V : sectors.SectorDecomposition Y) (f : X ⟶ Y) (q : T.Index)
      (p : V.Index)
    (hne : T.sectorIndex q ≠ V.sectorIndex p) : T.incl q ≫ f ≫ V.retr p ≫ V.incl p = 0 := by
  have hz := sectors.separate (T.sectorIndex q) (V.sectorIndex p) hne (T.incl q ≫ f ≫ V.retr p)
  simpa only [Category.assoc, Limits.zero_comp] using
    congrArg (fun g => g ≫ V.incl p) hz

private theorem scalar_label_transport {i j : sectors.Index} (h : i = j)
    (f : sectors.rep i ⟶ sectors.rep j) :
    f = sectors.scalar cylinders f • eqToHom (congrArg sectors.rep h) := by
  subst j
  exact sectors.scalar_same cylinders f

theorem decomposition_component_eq {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (T : sectors.SectorDecomposition X) (V : sectors.SectorDecomposition Y) (f : X ⟶ Y) (q : T.Index)
      (p : V.Index)
    (h : T.sectorIndex q = V.sectorIndex p) :
    T.incl q ≫ f ≫ V.retr p ≫ V.incl p =
      sectors.scalar cylinders (T.incl q ≫ f ≫ V.retr p) •
        (eqToHom (congrArg sectors.rep h) ≫ V.incl p) := by
  calc
    _ = (T.incl q ≫ f ≫ V.retr p) ≫ V.incl p := by simp only [Category.assoc]
    _ = (sectors.scalar cylinders (T.incl q ≫ f ≫ V.retr p) •
        eqToHom (congrArg sectors.rep h)) ≫ V.incl p :=
      congrArg (fun g => g ≫ V.incl p) (scalar_label_transport sectors h _)
    _ = _ := by rw [Linear.smul_comp]

/-- Project a reverse-swapped occurrence onto one occurrence of the
target resolution, retaining its inclusion in that target. -/
def swapComponent (i j : sectors.Index) (q : symmetricLaws.FusionBasisIndex sectors j i)
    (p : symmetricLaws.FusionBasisIndex sectors i j) :
    sectors.rep (symmetricLaws.outputSector sectors j i q) ⟶ symmetricLaws.pairObj sectors i j :=
  (symmetricLaws.fusionDecomposition sectors j i).incl q ≫ (symmetricLaws.swapSector sectors j i).hom ≫
    (symmetricLaws.fusionDecomposition sectors i j).retr p ≫ (symmetricLaws.fusionDecomposition sectors i
      j).incl p

/-- The components exhaust the reverse-swapped occurrence. -/
theorem swapComponent_sum (i j : sectors.Index) (q : symmetricLaws.FusionBasisIndex sectors j i) :
    (∑ p, symmetricLaws.swapComponent sectors i j q p) =
      (symmetricLaws.resolution sectors j i).incl q ≫ (symmetricLaws.swapSector sectors j i).hom :=
  decomposition_component_sum sectors (symmetricLaws.fusionDecomposition sectors j i)
    (symmetricLaws.fusionDecomposition sectors i j) (symmetricLaws.swapSector sectors j i).hom q

/-- Distinct representative labels have no component between them. -/
theorem swapComponent_zero (i j : sectors.Index) (q : symmetricLaws.FusionBasisIndex sectors j i)
    (p : symmetricLaws.FusionBasisIndex sectors i j)
    (hne : symmetricLaws.outputSector sectors j i q ≠ symmetricLaws.outputSector sectors i j p) :
    symmetricLaws.swapComponent sectors i j q p = 0 :=
  decomposition_component_zero sectors (symmetricLaws.fusionDecomposition sectors j i)
    (symmetricLaws.fusionDecomposition sectors i j)
    (symmetricLaws.swapSector sectors j i).hom q p hne

/-- Equal-label components have the conjugate coefficient of the
forward swap matrix. -/
theorem swapComponent_eq
    (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (i j : sectors.Index) (q : symmetricLaws.FusionBasisIndex sectors j i)
      (p : symmetricLaws.FusionBasisIndex sectors i j)
    (h : symmetricLaws.outputSector sectors j i q = symmetricLaws.outputSector sectors i j p) :
    symmetricLaws.swapComponent sectors i j q p = star (symmetricLaws.swapMatrix sectors i j q p) •
      (eqToHom (congrArg sectors.rep h) ≫ (symmetricLaws.resolution sectors i j).incl p) := by
  have hcoeff : sectors.scalar cylinders ((symmetricLaws.fusionDecomposition sectors j i).incl q ≫
    (symmetricLaws.swapSector sectors j i).hom ≫
      (symmetricLaws.fusionDecomposition sectors i j).retr p) = star (symmetricLaws.swapMatrix sectors i j
        q p) := by
    change symmetricLaws.swapMatrix sectors j i p q = star (symmetricLaws.swapMatrix sectors i j q p)
    exact congrArg (fun M => M p q) (symmetricLaws.swapMatrix_reverse sectors inv i j)
  exact (decomposition_component_eq sectors (symmetricLaws.fusionDecomposition sectors j i)
    (symmetricLaws.fusionDecomposition sectors i j)
    (symmetricLaws.swapSector sectors j i).hom q p h).trans
      (congrArg (fun c : ℂ => c •
        (eqToHom (congrArg sectors.rep h) ≫ (symmetricLaws.fusionDecomposition sectors i j).incl p)) hcoeff)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
