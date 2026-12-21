module

public import Wormholes.FiberMap
public import Wormholes.BoundaryMultiplier
public import Wormholes.RealizesPost

/-!
# Boundary identifications on the sector Hilbert spaces

The regular postcomposition families have their adjoints as inverses.
These equations persist on the Hilbert sums, and supported arrows realizing
a boundary identification act by postcomposition on the generators.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.SectorRepresentatives

open BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {A B C : Obj} {X Y : ProjectorImage bordisms partitionFunction traceFolds} {i : sectors.Index}

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

private theorem fiberMap_eq_of_eq {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A B}
    {hT : InBicommutant partitionFunction traceFolds leftFamily₁} {hV : InBicommutant partitionFunction
      traceFolds leftFamily₂} (h : leftFamily₁ = leftFamily₂) :
    sectors.fiberMap cylinders leftFamily₁ hT = sectors.fiberMap cylinders leftFamily₂ hV := by
  subst leftFamily₂
  rfl

theorem fiberMap_inverse {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction B A}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hV : InBicommutant partitionFunction
      traceFolds leftFamily₂)
    (h : (fun X => (leftFamily₂ X).comp (leftFamily₁ X)) = fun X => ContinuousLinearMap.id ℂ
      (bordisms.HSHom partitionFunction X A)) :
    Function.LeftInverse (sectors.fiberMap cylinders leftFamily₂ hV) (sectors.fiberMap cylinders leftFamily₁
      hT) := by
  intro x
  rw [← ContinuousLinearMap.comp_apply, ← sectors.fiberMap_comp,
    sectors.fiberMap_eq_of_eq cylinders (hV := inBicommutant_id partitionFunction traceFolds A) h,
      sectors.fiberMap_id,
    ContinuousLinearMap.id_apply]

variable (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)

/-- The action of a geometric boundary identification on every simple column. -/
def fiberPost (u : boundaryOps.Iso A B) : sectors.extendedHilbert cylinders A ≃ₗᵢ[ℂ] sectors.extendedHilbert
    cylinders B := by
  let h := ketBoundaryIsos.postFamily_mem partitionFunction gluing traceFolds u
  let e : sectors.extendedHilbert cylinders A ≃ₗ[ℂ] sectors.extendedHilbert cylinders B :=
    { (sectors.fiberMap cylinders _ h).toLinearMap with
      invFun := sectors.fiberMap cylinders _ (inBicommutant_adjoint partitionFunction traceFolds h)
      left_inv := sectors.fiberMap_inverse cylinders h (inBicommutant_adjoint partitionFunction traceFolds h)
        (ketBoundaryIsos.postFamily_adjoint_comp partitionFunction u)
      right_inv := sectors.fiberMap_inverse cylinders (inBicommutant_adjoint partitionFunction traceFolds h) h
        (ketBoundaryIsos.postFamily_comp_adjoint partitionFunction u) }
  apply e.isometryOfInner
  intro x y
  change inner ℂ (sectors.fiberMap cylinders _ h x) (sectors.fiberMap cylinders _ h y) = _
  rw [← ContinuousLinearMap.adjoint_inner_right, sectors.fiberMap_adjoint]
  exact congrArg (inner ℂ x) (e.left_inv y)

theorem fiberPost_apply (u : boundaryOps.Iso A B) (x : sectors.extendedHilbert cylinders A) :
    sectors.fiberPost cylinders ketBoundaryIsos gluing u x = sectors.fiberMap cylinders
      (ketBoundaryIsos.postFamily partitionFunction u) (ketBoundaryIsos.postFamily_mem partitionFunction
      gluing traceFolds u) x := rfl

theorem fiberPost_ident (postLaws : boundaryOps.PostLaws) (A : Obj) (x : sectors.extendedHilbert cylinders A) :
    sectors.fiberPost cylinders ketBoundaryIsos gluing (boundaryOps.ident A) x = x := by
  rw [sectors.fiberPost_apply, sectors.fiberMap_eq_of_eq cylinders (hV := inBicommutant_id partitionFunction
    traceFolds A)
    (ketBoundaryIsos.postFamily_ident partitionFunction postLaws A), sectors.fiberMap_id,
      ContinuousLinearMap.id_apply]

theorem fiberPost_comp (postLaws : boundaryOps.PostLaws) (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B)
    (x : sectors.extendedHilbert cylinders A) :
    sectors.fiberPost cylinders ketBoundaryIsos gluing (boundaryOps.comp u v) x =
      sectors.fiberPost cylinders ketBoundaryIsos gluing u (sectors.fiberPost cylinders ketBoundaryIsos
      gluing v x) := by
  simp only [sectors.fiberPost_apply, ← ContinuousLinearMap.comp_apply, ← sectors.fiberMap_comp]
  exact DFunLike.congr_fun (sectors.fiberMap_eq_of_eq cylinders (ketBoundaryIsos.postFamily_comp
    partitionFunction postLaws u v)) x

/-- Postcomposition before or after applying an ordinary bordism agrees. -/
theorem fiberPost_regularL (u : boundaryOps.Iso B C) (f : bordisms.Hom A B)
    (x : sectors.extendedHilbert cylinders A) :
    sectors.fiberMap cylinders _ (regularL_inBicommutant partitionFunction traceFolds (bordisms.ket
      partitionFunction (boundaryOps.post u f))) x =
      sectors.fiberPost cylinders ketBoundaryIsos gluing u (sectors.fiberMap cylinders _
        (regularL_inBicommutant partitionFunction traceFolds (bordisms.ket partitionFunction f)) x) := by
  apply lp.ext
  funext d
  apply Subtype.ext
  change compose partitionFunction traceFolds _ A C (bordisms.ket partitionFunction (boundaryOps.post u f))
    (x d).val =
    ketBoundaryIsos.postUnitary partitionFunction _ u (compose partitionFunction traceFolds _ A B
      (bordisms.ket partitionFunction f) (x d).val)
  rw [ketBoundaryIsos.postUnitary_compose partitionFunction gluing traceFolds u, ketBoundaryIsos.postUnitary_ket]

theorem fiberPost_basisTensor (u : boundaryOps.Iso X.obj Y.obj) {g : X ⟶ Y}
    (h : g.val = fun A => (ketBoundaryIsos.postFamily partitionFunction u A).comp (X.projector A))
    (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.fiberPost cylinders ketBoundaryIsos gluing u (sectors.basisTensor cylinders a f) =
      sectors.basisTensor cylinders a (f ≫ g) := by
  have he : sectors.hsSectorMap cylinders i _ (ketBoundaryIsos.postFamily_mem partitionFunction gluing
    traceFolds u) (sectors.sectorKet cylinders f) =
      sectors.sectorKet cylinders (f ≫ g) := by
    apply Subtype.ext
    change ketBoundaryIsos.postFamily partitionFunction u (sectors.rep i).obj ((repHSProjector cylinders
      sectors i).outKet f) =
      g.val (sectors.rep i).obj (f.val (sectors.rep i).obj (repHSProjector cylinders sectors i).ket)
    rw [h, ContinuousLinearMap.comp_apply, f.property.2.1]
    rfl
  rw [sectors.fiberPost_apply, basisTensor, basisTensor, sectors.fiberMap_single, map_smul, he]

theorem fiberPost_gen_of_realizes (symmetricLaws : boundaryOps.SymmetricLaws)
    (u : boundaryOps.Iso X.obj Y.obj) {g : X ⟶ Y} (h : symmetricLaws.RealizesPost u g)
    (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue u (sectors.basisTensor
      cylinders a f) = sectors.basisTensor cylinders a (f ≫ g) :=
  sectors.fiberPost_basisTensor cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue u h a f

end Wormholes.TracePairingData.SectorRepresentatives
