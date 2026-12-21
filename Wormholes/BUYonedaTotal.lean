module

public import WStar.HilbertTotal
public import Wormholes.BUPresentation
public import Wormholes.BUBlockDecomposition
public import Wormholes.BUYonedaVectors

/-!
# Simple tests span the value of each normal presheaf

Each summand in an atomic resolution factors through one of the simple
representatives. Normality passes the weak-star resolution to the identity
on the target Hilbert space.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

variable (F : (CBU.{w} bordisms partitionFunction traceFolds)ᵒᵖ ⥤ HilbertCat.{0,max w v r} ℂ)
  [F.Additive]
  (n : presentation.opposite.Normal WStar.Hilbert.presentation F)
  (u : ∀ i, sectorHilbert sectors cylinders i Y ≃ₗᵢ[ℂ] F.obj (Opposite.op (sector sectors i)))

include cylinders n in
theorem total (X : CBU.{w} bordisms partitionFunction traceFolds) (z : F.obj (Opposite.op X))
    (hz : ∀ i (a : X ⟶ sector sectors i) (y : F.obj (Opposite.op (sector sectors i))),
      inner ℂ (WStar.Hilbert.pull F a y) z = 0) : z = 0 := by
  obtain ⟨d⟩ := atomic cylinders X
  refine WStar.Hilbert.total_of_factors (fun i => sector sectors i)
    (fun j : d.occurrences => j.val.range) n d.tendsto_cut ?_ z hz
  intro j
  obtain ⟨i,e,_⟩ := sector_covers_minimal.{w} sectors j.val.obj j.val.minimal
  refine ⟨i,dagger j.val.inclusion ≫ e.inv,e.hom ≫ j.val.inclusion,?_⟩
  rw [SectorIn.range, Category.assoc, Iso.inv_hom_id_assoc]

include n in
theorem vector_dense (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (Submodule.span ℂ (Set.range (fun d : Σ i, sectorHilbert sectors cylinders i Y × incomingSectorHilbert
      sectors cylinders i X =>
      vector sectors cylinders F u X d.1 d.2.1 d.2.2))).topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply eq_bot_iff.mpr
  intro z hz
  rw [Submodule.mem_bot]
  apply total sectors cylinders F n X z
  intro i a y
  obtain ⟨v,rfl⟩ := (u i).surjective y
  apply (Submodule.mem_orthogonal _ z).mp hz
  exact Submodule.subset_span ⟨⟨i,v,a⟩,rfl⟩

end Overlap
end Wormholes.TracePairingData.CBU
