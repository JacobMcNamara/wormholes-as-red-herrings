module

public import Wormholes.ImageTensor
public import Wormholes.SectorDecomposition

/-!
# Refining frames on tensor products

Tensor each summand of a finite orthogonal decomposition with a fixed
object. A frame for each resulting summand gives a frame for the product,
indexed by the pair of successive occurrences. Both tensor orders are
available without choosing an associator or a symmetry.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {disjointUnion :
    bordisms.TensorData}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {X : ProjectorImage bordisms partitionFunction traceFolds}

/-- Refine an orthogonal decomposition by a separate frame on each
summand. The index retains both the outer and the inner occurrences. -/
def combine {I : Type*} [Fintype I] (Y : I → ProjectorImage bordisms partitionFunction traceFolds)
    (inc : ∀ i, Y i ⟶ X) (ret : ∀ i, X ⟶ Y i) (V : ∀ i, sectors.SectorDecomposition (Y i))
    (hd : ∀ i, ret i = imageDagger partitionFunction traceFolds (inc i))
    (hi : ∀ i, inc i ≫ ret i = 𝟙 (Y i))
    (ho : ∀ i j, i ≠ j → inc i ≫ ret j = 0)
    (ht : ∑ i, ret i ≫ inc i = 𝟙 X) : sectors.SectorDecomposition X where
  Index := Σ i, (V i).Index
  finite := inferInstance
  sectorIndex p := (V p.1).sectorIndex p.2
  incl p := (V p.1).incl p.2 ≫ inc p.1
  retr p := ret p.1 ≫ (V p.1).retr p.2
  retr_eq_dagger p := by
    rw [imageDagger_comp, hd, (V p.1).retr_eq_dagger]
  incl_retr p := by
    rw [Category.assoc, ← Category.assoc (inc p.1), hi, Category.id_comp, (V p.1).incl_retr]
  incl_retr_zero := by
    rintro ⟨i, p⟩ ⟨j, q⟩ hpq
    dsimp only
    rw [Category.assoc, ← Category.assoc (inc i)]
    by_cases h : i = j
    · subst j
      rw [hi, Category.id_comp]
      exact (V i).incl_retr_zero p q (fun e => hpq (congrArg (Sigma.mk i) e))
    · rw [ho i j h, Limits.zero_comp, Limits.comp_zero]
  total_id := by
    rw [Fintype.sum_sigma, ← ht]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, (V i).total_id, Category.id_comp]

variable (T : sectors.SectorDecomposition X) (partialComposition : disjointUnion.PartialComposition)
  (cylinders : bordisms.CylinderSemigroup) (hL : partialComposition.Gluing)
  (Y : ProjectorImage bordisms partitionFunction traceFolds)

/-- Tensor the frame of the first factor on the right by a fixed object,
then resolve the resulting products. -/
def tensorRight (V : ∀ i, sectors.SectorDecomposition (partialComposition.tensorObj partitionFunction
    traceFolds cylinders hL (sectors.rep (T.sectorIndex i)) Y)) :
    sectors.SectorDecomposition (partialComposition.tensorObj partitionFunction traceFolds cylinders hL X Y) :=
  combine (fun i => partialComposition.tensorObj partitionFunction traceFolds cylinders hL (sectors.rep
    (T.sectorIndex i)) Y)
    (fun i => partialComposition.tensorHom partitionFunction traceFolds cylinders hL (T.incl i) (𝟙 Y))
    (fun i => partialComposition.tensorHom partitionFunction traceFolds cylinders hL (T.retr i) (𝟙 Y)) V
    (by intro i; rw [partialComposition.dagger_tensorHom, T.retr_eq_dagger, imageDagger_id])
    (by intro i; rw [← partialComposition.tensorHom_comp, T.incl_retr, Category.id_comp, partialComposition.tensorHom_id])
    (by
      intro i j hij
      rw [← partialComposition.tensorHom_comp, T.incl_retr_zero i j hij, partialComposition.tensorHom_zero_left])
    (by
      simp only [← partialComposition.tensorHom_comp, Category.id_comp]
      rw [← partialComposition.tensorHom_sum_left, T.total_id, partialComposition.tensorHom_id])

/-- Tensor the frame of the second factor on the left by a fixed object,
then resolve the resulting products. -/
def tensorLeft (V : ∀ i, sectors.SectorDecomposition (partialComposition.tensorObj partitionFunction traceFolds
    cylinders hL Y (sectors.rep (T.sectorIndex i)))) :
    sectors.SectorDecomposition (partialComposition.tensorObj partitionFunction traceFolds cylinders hL Y X) :=
  combine (fun i => partialComposition.tensorObj partitionFunction traceFolds cylinders hL Y (sectors.rep
    (T.sectorIndex i)))
    (fun i => partialComposition.tensorHom partitionFunction traceFolds cylinders hL (𝟙 Y) (T.incl i))
    (fun i => partialComposition.tensorHom partitionFunction traceFolds cylinders hL (𝟙 Y) (T.retr i)) V
    (by intro i; rw [partialComposition.dagger_tensorHom, T.retr_eq_dagger, imageDagger_id])
    (by intro i; rw [← partialComposition.tensorHom_comp, T.incl_retr, Category.id_comp, partialComposition.tensorHom_id])
    (by
      intro i j hij
      rw [← partialComposition.tensorHom_comp, T.incl_retr_zero i j hij,
        partialComposition.tensorHom_zero_right])
    (by
      simp only [← partialComposition.tensorHom_comp, Category.id_comp]
      rw [← partialComposition.tensorHom_sum_right, T.total_id, partialComposition.tensorHom_id])

end Wormholes.TracePairingData.SectorRepresentatives.SectorDecomposition
