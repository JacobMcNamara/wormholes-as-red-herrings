module

public import Wormholes.MorphismReindex
public import Wormholes.GramTransport

/-!
# Unitary changes of objects in arrow diagrams

After pulling a diagram family back along a map of labels and relabeling
the matrix coordinates, each projection object can be replaced by a
unitarily isomorphic one. The new witnesses need only represent their
respective projections.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
  [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (diagrams : MorphismDiagrams X E x) (cylinders : bordisms.CylinderSemigroup) (f : κ → ι)
  {E' : κ → Type*} [∀ j, Fintype (E' j)] (e : ∀ j, E' j ≃ E (f j))
  {Y : κ → ProjectorImage bordisms partitionFunction traceFolds} (y : ∀ j, (Y j).HSProjector)
  (u : ∀ j, Y j ≅ X (f j)) (hu : ∀ j, (u j).inv = imageDagger partitionFunction traceFolds (u j).hom)

/-- Transport the arrow in a pair to the old objects. -/
def unitaryBack (E' : κ → Type*) (i j : κ) :
    MatrixMorphismPair (Y j) (Y i) (E' j) (E' i) →ₗ[ℂ]
      MatrixMorphismPair (X (f j)) (X (f i)) (E' j) (E' i) where
  toFun p := (p.1, (u j).inv ≫ p.2 ≫ (u i).hom)
  map_add' a b := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c a := by
    refine Prod.ext rfl ?_
    simp only [Prod.smul_snd, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

/-- Pull back a system through label maps, matrix index equivalences, and
unitary identifications of projection objects. -/
def change : MorphismDiagrams Y E' y where
  hom i j := ((diagrams.reindex f (fun k => (e k).symm)).hom i j).comap
    (unitaryBack f u E' i j)
  identity i := by
    change ((1 : Matrix (E' i) (E' i) ℂ), (u i).inv ≫ 𝟙 (Y i) ≫ (u i).hom) ∈
      (diagrams.reindex f (fun k => (e k).symm)).hom i i
    rw [Category.id_comp, Iso.inv_hom_id]
    exact (diagrams.reindex f (fun k => (e k).symm)).identity i
  dagger := by
    intro i j a ha
    have h := (diagrams.reindex f (fun k => (e k).symm)).dagger (i := i) (j := j)
      (unitaryBack f u E' i j a) ha
    change (a.1ᴴ, imageDagger partitionFunction traceFolds ((u j).inv ≫ a.2 ≫ (u i).hom)) ∈
      (diagrams.reindex f (fun k => (e k).symm)).hom j i at h
    rw [imageDagger_comp, imageDagger_comp, ← hu i, hu j,
      imageDagger_invol, Category.assoc] at h
    exact h
  comp := by
    intro i j k a b ha hb
    have h := (diagrams.reindex f (fun k => (e k).symm)).comp (i := i) (j := j) (k := k)
      (unitaryBack f u E' i j a) (unitaryBack f u E' j k b) ha hb
    change (a.1 * b.1, ((u k).inv ≫ b.2 ≫ (u j).hom) ≫ (u j).inv ≫ a.2 ≫ (u i).hom) ∈
      (diagrams.reindex f (fun k => (e k).symm)).hom i k at h
    change (a.1 * b.1, (u k).inv ≫ (b.2 ≫ a.2) ≫ (u i).hom) ∈
      (diagrams.reindex f (fun k => (e k).symm)).hom i k
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h
  gram := by
    intro i j a ha b hb
    exact ((diagrams.reindex f (fun k => (e k).symm)).gram i j
      (unitaryBack f u E' i j a) ha (unitaryBack f u E' i j b) hb).trans
        ((y j).outKet_inner_transport cylinders (x (f j)) (y i) (u j) (u i) (hu j) (hu i) a.2 b.2)

theorem change_mem_iff (i j : κ) (p : MatrixMorphismPair (Y j) (Y i) (E' j) (E' i)) :
    p ∈ (diagrams.change cylinders f e y u hu).hom i j ↔
      (p.1.submatrix (e i).symm (e j).symm, (u j).inv ≫ p.2 ≫ (u i).hom) ∈
        diagrams.hom (f i) (f j) := Iff.rfl

end Wormholes.TracePairingData.MorphismDiagrams
