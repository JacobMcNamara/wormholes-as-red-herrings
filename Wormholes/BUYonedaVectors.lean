module

public import WStar.HilbertPresheaf
public import Wormholes.BUYonedaFunctor

/-!
# Overlap vectors in a linear dagger presheaf

The value at a simple test determines its entire family of pure overlap
vectors. The dagger fixes the Gram matrix independently of normality.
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

open WStar.Hilbert

variable (F : (CBU.{w} bordisms partitionFunction traceFolds)ᵒᵖ ⥤ HilbertCat.{0,max w v r} ℂ)
  [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  (u : ∀ i, sectorHilbert sectors cylinders i Y ≃ₗᵢ[ℂ] F.obj (Opposite.op (sector sectors i)))

def vector (X : CBU.{w} bordisms partitionFunction traceFolds) (i : sectors.Index)
    (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) : F.obj (Opposite.op X) :=
  pull F (show X ⟶ sector sectors i from x) (u i y)

theorem vector_gram (X : CBU.{w} bordisms partitionFunction traceFolds) (i : sectors.Index)
    (y y' : sectorHilbert sectors cylinders i Y)
    (x x' : incomingSectorHilbert sectors cylinders i X) :
    inner ℂ (vector sectors cylinders F u X i y x) (vector sectors cylinders F u X i y' x') =
      inner ℂ y y' * inner ℂ x x' := by
  have h : TauCeti.dagger (show X ⟶ sector sectors i from x) ≫
      (show X ⟶ sector sectors i from x') = inner ℂ x x' • 𝟙 _ :=
    incoming_spec (sector_simple sectors cylinders i) x x'
  unfold vector
  rw [pull_gram, h, pull_smul_id, inner_smul_right, LinearIsometryEquiv.inner_map_map,
    mul_comm]

omit [F.Linear ℂ] in
theorem vector_orthogonal (X : CBU.{w} bordisms partitionFunction traceFolds) (i j : sectors.Index) (h : i ≠ j)
    (y : sectorHilbert sectors cylinders i Y) (x : incomingSectorHilbert sectors cylinders i X)
    (y' : sectorHilbert sectors cylinders j Y) (x' : incomingSectorHilbert sectors cylinders j X) :
    inner ℂ (vector sectors cylinders F u X i y x) (vector sectors cylinders F u X j y' x') = 0 := by
  unfold vector
  have e := sector_orthogonal sectors h (TauCeti.dagger (show X ⟶ sector sectors i from x) ≫
    (show X ⟶ sector sectors j from x'))
  rw [pull_gram, e, pull_zero, inner_zero_right]

omit [F.Additive] [F.Linear ℂ] [F.PreservesDagger] in
theorem vector_natural (f : X ⟶ X') (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X') :
    vector sectors cylinders F u X i y (incomingMap (sector_simple sectors cylinders i) f x) =
      pull F f (vector sectors cylinders F u X' i y x) :=
  DFunLike.congr_fun (pull_comp F f (show X' ⟶ sector sectors i from x)) (u i y)

end Overlap
end Wormholes.TracePairingData.CBU
