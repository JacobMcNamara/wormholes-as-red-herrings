module

public import Wormholes.BoundaryMultiplier
public import Wormholes.ProjectorImage

/-!
# Restricting boundary unitaries to projection objects

A boundary relabeling that intertwines two regular projections restricts
to a unitary isomorphism of their projection objects. Completed composition
naturality of regular representatives suffices for the intertwining equation.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets}
  (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
    (gluing : boundaryOps.Gluing) (traceFolds : bordisms.TraceFolds)

/-- Restrict the boundary relabeling family to intertwined projections. -/
def restrictPostHom (x y : ProjectorImage bordisms partitionFunction traceFolds)
    (u : boundaryOps.Iso x.obj y.obj)
    (h : ∀ X v, ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v) =
      y.projector X (ketBoundaryIsos.postFamily partitionFunction u X v)) : x ⟶ y :=
  ⟨fun X => (ketBoundaryIsos.postFamily partitionFunction u X).comp (x.projector X),
    inBicommutant_comp partitionFunction traceFolds x.isProjector.mem (ketBoundaryIsos.postFamily_mem
      partitionFunction gluing traceFolds u),
    fun X v => by
      change y.projector X (ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v)) =
        ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v)
      rw [← h, x.isProjector.idem],
    fun X v => by
      change ketBoundaryIsos.postFamily partitionFunction u X (x.projector X (x.projector X v)) =
        ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v)
      rw [x.isProjector.idem]⟩

@[simp]
theorem restrictPostHom_val (x y : ProjectorImage bordisms partitionFunction traceFolds)
    (u : boundaryOps.Iso x.obj y.obj)
    (h : ∀ X v, ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v) =
      y.projector X (ketBoundaryIsos.postFamily partitionFunction u X v)) :
    (ketBoundaryIsos.restrictPostHom partitionFunction gluing traceFolds x y u h).val =
      fun X => (ketBoundaryIsos.postFamily partitionFunction u X).comp (x.projector X) := rfl

/-- The restriction is an isomorphism, with the restricted adjoint as inverse. -/
def restrictPostIso (x y : ProjectorImage bordisms partitionFunction traceFolds)
    (u : boundaryOps.Iso x.obj y.obj)
    (h : ∀ X v, ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v) =
      y.projector X (ketBoundaryIsos.postFamily partitionFunction u X v)) : x ≅ y where
  hom := ketBoundaryIsos.restrictPostHom partitionFunction gluing traceFolds x y u h
  inv := imageDagger partitionFunction traceFolds (ketBoundaryIsos.restrictPostHom partitionFunction gluing
    traceFolds x y u h)
  hom_inv_id := by
    apply Subtype.ext
    funext X
    ext v
    change ((ketBoundaryIsos.postFamily partitionFunction u X).comp (x.projector X)).adjoint
      (ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v)) = x.projector X v
    have hadj : (ketBoundaryIsos.postFamily partitionFunction u X).adjoint =
        (ketBoundaryIsos.postUnitary partitionFunction X u).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
      (ketBoundaryIsos.postUnitary partitionFunction X u).adjoint_eq_symm
    rw [ContinuousLinearMap.adjoint_comp, x.isProjector.self,
      ContinuousLinearMap.comp_apply, hadj, ketBoundaryIsos.postFamily_apply]
    change x.projector X ((ketBoundaryIsos.postUnitary partitionFunction X u).symm
      (ketBoundaryIsos.postUnitary partitionFunction X u (x.projector X v))) = x.projector X v
    rw [LinearIsometryEquiv.symm_apply_apply, x.isProjector.idem]
  inv_hom_id := by
    apply Subtype.ext
    funext X
    ext v
    change ketBoundaryIsos.postFamily partitionFunction u X (x.projector X
      (((ketBoundaryIsos.postFamily partitionFunction u X).comp (x.projector X)).adjoint v)) = y.projector X v
    have hadj : (ketBoundaryIsos.postFamily partitionFunction u X).adjoint =
        (ketBoundaryIsos.postUnitary partitionFunction X u).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
      (ketBoundaryIsos.postUnitary partitionFunction X u).adjoint_eq_symm
    rw [ContinuousLinearMap.adjoint_comp, x.isProjector.self,
      ContinuousLinearMap.comp_apply, x.isProjector.idem, h,
      hadj, ketBoundaryIsos.postFamily_apply]
    change y.projector X (ketBoundaryIsos.postUnitary partitionFunction X u ((ketBoundaryIsos.postUnitary
      partitionFunction X u).symm v)) =
      y.projector X v
    rw [LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem restrictPostIso_hom_val (x y : ProjectorImage bordisms partitionFunction traceFolds)
    (u : boundaryOps.Iso x.obj y.obj)
    (h : ∀ X v, ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v) =
      y.projector X (ketBoundaryIsos.postFamily partitionFunction u X v)) :
    (ketBoundaryIsos.restrictPostIso partitionFunction gluing traceFolds x y u h).hom.val =
      fun X => (ketBoundaryIsos.postFamily partitionFunction u X).comp (x.projector X) := rfl

/-- The restricted isomorphism is unitary in the projection category. -/
theorem restrictPostIso_unitary (x y : ProjectorImage bordisms partitionFunction traceFolds)
    (u : boundaryOps.Iso x.obj y.obj)
    (h : ∀ X v, ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v) =
      y.projector X (ketBoundaryIsos.postFamily partitionFunction u X v)) :
    (ketBoundaryIsos.restrictPostIso partitionFunction gluing traceFolds x y u h).inv =
      imageDagger partitionFunction traceFolds (ketBoundaryIsos.restrictPostIso partitionFunction gluing
        traceFolds x y u h).hom := rfl

/-- Naturality with the completed regular representatives is precisely the
intertwining equation needed to restrict the boundary unitary. -/
theorem postFamily_intertwines_of_regular (x y : ProjectorImage bordisms partitionFunction traceFolds)
    (u : boundaryOps.Iso x.obj y.obj) (a : bordisms.HSHom partitionFunction x.obj x.obj)
      (b : bordisms.HSHom partitionFunction y.obj y.obj)
    (ha : regularL partitionFunction traceFolds a = x.projector) (hb : regularL partitionFunction traceFolds
      b = y.projector)
    (hnat : ∀ (X : Obj) (v : bordisms.HSHom partitionFunction X x.obj),
      ketBoundaryIsos.postUnitary partitionFunction X u (compose partitionFunction traceFolds X x.obj x.obj
        a v) =
        compose partitionFunction traceFolds X y.obj y.obj b (ketBoundaryIsos.postUnitary partitionFunction
          X u v)) :
    ∀ X v, ketBoundaryIsos.postFamily partitionFunction u X (x.projector X v) =
      y.projector X (ketBoundaryIsos.postFamily partitionFunction u X v) := by
  intro X v
  have h := hnat X v
  change ketBoundaryIsos.postFamily partitionFunction u X (regularL partitionFunction traceFolds a X v) =
    regularL partitionFunction traceFolds b X (ketBoundaryIsos.postFamily partitionFunction u X v) at h
  simpa only [ha, hb] using h

/-- Restrict directly using naturality of the two regular representatives. -/
def restrictPostIsoOfRegular (x y : ProjectorImage bordisms partitionFunction traceFolds)
    (u : boundaryOps.Iso x.obj y.obj) (a : bordisms.HSHom partitionFunction x.obj x.obj)
      (b : bordisms.HSHom partitionFunction y.obj y.obj)
    (ha : regularL partitionFunction traceFolds a = x.projector) (hb : regularL partitionFunction traceFolds
      b = y.projector)
    (hnat : ∀ (X : Obj) (v : bordisms.HSHom partitionFunction X x.obj),
      ketBoundaryIsos.postUnitary partitionFunction X u (compose partitionFunction traceFolds X x.obj x.obj
        a v) =
        compose partitionFunction traceFolds X y.obj y.obj b (ketBoundaryIsos.postUnitary partitionFunction
          X u v)) : x ≅ y :=
  ketBoundaryIsos.restrictPostIso partitionFunction gluing traceFolds x y u
    (ketBoundaryIsos.postFamily_intertwines_of_regular partitionFunction traceFolds x y u a b ha hb hnat)

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
