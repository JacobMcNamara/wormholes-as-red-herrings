module

public import Wormholes.MorphismChange
public import Wormholes.MorphismEvaluation

/-!
# Evaluation under unitary changes of objects and coordinates

The intrinsic pairing criterion identifies evaluation after a change of
labels, matrix coordinates, and projection objects. No compatibility
between the chosen resolutions is required.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

private theorem reindex_pairing {I J I' J' : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (e : I' ≃ I) (f : J' ≃ J) (p : Matrix I' J' ℂ) (m : Matrix I J ℂ) :
    (pᴴ * m.submatrix e f).trace = ((p.submatrix e.symm f.symm)ᴴ * m).trace := by
  have hm : (m.submatrix e f).submatrix e.symm f.symm = m := by
    ext a b
    simp
  conv_rhs =>
    rw [← hm, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  exact (f.symm.sum_comp (fun k => (pᴴ * m.submatrix e f) k k)).symm

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
  [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (diagrams : MorphismDiagrams X E x) (cylinders : bordisms.CylinderSemigroup) (f : κ → ι)
  {E' : κ → Type*} [∀ j, Fintype (E' j)] (e : ∀ j, E' j ≃ E (f j))
  {Y : κ → ProjectorImage bordisms partitionFunction traceFolds} (y : ∀ j, (Y j).HSProjector)
  (u : ∀ j, Y j ≅ X (f j))
  (hu : ∀ j, (u j).inv = imageDagger partitionFunction traceFolds (u j).hom)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i)) (T' : ∀ j, sectors.Resolution (Y j))

/-- Evaluation commutes with relabeling and unitary changes of objects, for
arbitrary choices of resolutions on the original and changed families. -/
theorem eval_change (i j : κ) (g : Y j ⟶ Y i) :
    (diagrams.change cylinders f e y u hu).eval cylinders hi T' i j g =
      (diagrams.eval cylinders hi T (f i) (f j) ((u j).inv ≫ g ≫ (u i).hom)).submatrix (e i) (e j) := by
  let m := diagrams.eval cylinders hi T (f i) (f j) ((u j).inv ≫ g ≫ (u i).hom)
  have hm := diagrams.evaluates cylinders hi T (f i) (f j) ((u j).inv ≫ g ≫ (u i).hom)
  apply ((diagrams.change cylinders f e y u hu).evaluates cylinders hi T' i j g).unique
  change MatrixMorphismPair.Evaluates (y j) ((diagrams.change cylinders f e y u hu).hom i j) g
    (m.submatrix (e i) (e j))
  constructor
  · obtain ⟨a,ha⟩ := hm.1
    refine ⟨(u j).hom ≫ a ≫ (u i).inv, ?_⟩
    apply (diagrams.change_mem_iff cylinders f e y u hu i j _).mpr
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id] using ha
  · intro p hp
    have he := hm.2 _ ((diagrams.change_mem_iff cylinders f e y u hu i j p).mp hp)
    exact (reindex_pairing (e i) (e j) p.1 m).trans
      (he.trans ((y j).outKet_inner_transport cylinders (x (f j)) (y i)
        (u j) (u i) (hu j) (hu i) p.2 g))

end Wormholes.TracePairingData.MorphismDiagrams
