module

public import Wormholes.BoundaryMultiplier
public import Wormholes.FusionDimension

/-!
# Tensor products of projection objects and supported arrows

The product of two supported arrows is supported by the products of the
endpoint projections. The resulting tensor operation is complex bilinear,
preserves daggers and composition, and agrees on representatives with
the objects used for the fusion resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.TensorData.PartialComposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {disjointUnion :
    bordisms.TensorData}
  (partialComposition : disjointUnion.PartialComposition) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (cylinders : bordisms.CylinderSemigroup)
  (hL : partialComposition.Gluing) {X Y V A B C : ProjectorImage bordisms partitionFunction traceFolds}

/-- Disjoint union of the boundaries with the product projection. -/
def tensorObj (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    ProjectorImage bordisms partitionFunction traceFolds where
  obj := disjointUnion.obj X.obj Y.obj
  projector := partialComposition.product partitionFunction X.projector Y.projector
  isProjector := partialComposition.product_isProjector partitionFunction traceFolds cylinders hL X.isProjector
    Y.isProjector

theorem tensorObj_rep (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (i j : sectors.Index) :
    partialComposition.tensorObj partitionFunction traceFolds cylinders hL (sectors.rep i) (sectors.rep j) =
      sectors.fusionObject cylinders partialComposition hL i j := rfl

@[simp]
theorem tensorObj_obj (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    (partialComposition.tensorObj partitionFunction traceFolds cylinders hL X Y).obj =
      disjointUnion.obj X.obj Y.obj := rfl

@[simp]
theorem tensorObj_projector (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    (partialComposition.tensorObj partitionFunction traceFolds cylinders hL X Y).projector =
      partialComposition.product partitionFunction X.projector Y.projector := rfl

/-- The product of the underlying families is supported at both ends. -/
def tensorHom (f : X ⟶ Y) (g : A ⟶ B) :
    partialComposition.tensorObj partitionFunction traceFolds cylinders hL X A ⟶
      partialComposition.tensorObj partitionFunction traceFolds cylinders hL Y B := by
  refine ⟨partialComposition.product partitionFunction f.val g.val, partialComposition.product_inBicommutant
    partitionFunction traceFolds cylinders hL f.property.1 g.property.1,
    ?_, ?_⟩
  · have hf : (fun T => (Y.projector T).comp (f.val T)) = f.val :=
      funext fun T => ContinuousLinearMap.ext (f.property.2.1 T)
    have hg : (fun T => (B.projector T).comp (g.val T)) = g.val :=
      funext fun T => ContinuousLinearMap.ext (g.property.2.1 T)
    have h := partialComposition.product_comp partitionFunction traceFolds cylinders hL Y.projector g.val
      f.property.1 B.isProjector.mem
    rw [hf, hg] at h
    intro T x
    exact DFunLike.congr_fun (congrFun h.symm T) x
  · have hf : (fun T => (f.val T).comp (X.projector T)) = f.val :=
      funext fun T => ContinuousLinearMap.ext (f.property.2.2 T)
    have hg : (fun T => (g.val T).comp (A.projector T)) = g.val :=
      funext fun T => ContinuousLinearMap.ext (g.property.2.2 T)
    have h := partialComposition.product_comp partitionFunction traceFolds cylinders hL f.val A.projector
      X.isProjector.mem g.property.1
    rw [hf, hg] at h
    intro T x
    exact DFunLike.congr_fun (congrFun h.symm T) x

@[simp]
theorem tensorHom_val (f : X ⟶ Y) (g : A ⟶ B) :
    (partialComposition.tensorHom partitionFunction traceFolds cylinders hL f g).val =
      partialComposition.product partitionFunction f.val g.val := rfl

@[simp]
theorem tensorHom_id (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL (𝟙 X)
      (𝟙 Y) = 𝟙 (partialComposition.tensorObj partitionFunction traceFolds cylinders hL X Y) := rfl

theorem tensorHom_comp (f : X ⟶ Y) (g : A ⟶ B) (u : Y ⟶ V) (v : B ⟶ C) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL (f ≫ u) (g ≫ v) =
      partialComposition.tensorHom partitionFunction traceFolds cylinders hL f g ≫
        partialComposition.tensorHom partitionFunction traceFolds cylinders hL u v :=
  Subtype.ext (partialComposition.product_comp partitionFunction traceFolds cylinders hL u.val g.val
    f.property.1 v.property.1)

theorem tensorHom_dagger (f : X ⟶ Y) (g : A ⟶ B) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL (imageDagger partitionFunction
      traceFolds f) (imageDagger partitionFunction traceFolds g) =
      imageDagger partitionFunction traceFolds (partialComposition.tensorHom partitionFunction traceFolds
        cylinders hL f g) :=
  Subtype.ext (partialComposition.product_adjoint partitionFunction traceFolds cylinders hL f.property.1
    g.property.1)

theorem dagger_tensorHom (f : X ⟶ Y) (g : A ⟶ B) :
    imageDagger partitionFunction traceFolds (partialComposition.tensorHom partitionFunction traceFolds
      cylinders hL f g) =
      partialComposition.tensorHom partitionFunction traceFolds cylinders hL (imageDagger partitionFunction
        traceFolds f) (imageDagger partitionFunction traceFolds g) :=
  (partialComposition.tensorHom_dagger partitionFunction traceFolds cylinders hL f g).symm

@[simp]
theorem tensorHom_zero_left (g : A ⟶ B) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL (0 : X ⟶ Y) g = 0 :=
  Subtype.ext (partialComposition.product_zero_left partitionFunction g.val)

@[simp]
theorem tensorHom_zero_right (f : X ⟶ Y) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL f (0 : A ⟶ B) = 0 :=
  Subtype.ext (partialComposition.product_zero_right partitionFunction f.val)

theorem tensorHom_add_left (f f' : X ⟶ Y) (g : A ⟶ B) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL (f + f') g =
      partialComposition.tensorHom partitionFunction traceFolds cylinders hL f g +
        partialComposition.tensorHom partitionFunction traceFolds cylinders hL f' g :=
  Subtype.ext (partialComposition.product_add_left partitionFunction f.val f'.val g.val)

theorem tensorHom_add_right (f : X ⟶ Y) (g g' : A ⟶ B) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL f (g + g') =
      partialComposition.tensorHom partitionFunction traceFolds cylinders hL f g +
        partialComposition.tensorHom partitionFunction traceFolds cylinders hL f g' :=
  Subtype.ext (partialComposition.product_add_right partitionFunction f.val g.val g'.val)

theorem tensorHom_smul_left (c : ℂ) (f : X ⟶ Y) (g : A ⟶ B) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL (c • f) g =
      c • partialComposition.tensorHom partitionFunction traceFolds cylinders hL f g :=
  Subtype.ext (partialComposition.product_smul_left partitionFunction c f.val g.val)

theorem tensorHom_smul_right (c : ℂ) (f : X ⟶ Y) (g : A ⟶ B) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL f (c • g) =
      c • partialComposition.tensorHom partitionFunction traceFolds cylinders hL f g :=
  Subtype.ext (partialComposition.product_smul_right partitionFunction c f.val g.val)

/-- Complex bilinear tensoring of supported arrows. -/
def tensorHomLinear : (X ⟶ Y) →ₗ[ℂ] (A ⟶ B) →ₗ[ℂ]
    (partialComposition.tensorObj partitionFunction traceFolds cylinders hL X A ⟶
      partialComposition.tensorObj partitionFunction traceFolds cylinders hL Y B) :=
  LinearMap.mk₂ ℂ (partialComposition.tensorHom partitionFunction traceFolds cylinders hL)
    (partialComposition.tensorHom_add_left partitionFunction traceFolds cylinders hL)
      (partialComposition.tensorHom_smul_left partitionFunction traceFolds cylinders hL)
    (partialComposition.tensorHom_add_right partitionFunction traceFolds cylinders hL)
      (partialComposition.tensorHom_smul_right partitionFunction traceFolds cylinders hL)

theorem tensorHom_sum_left {I : Type*} [Fintype I] (f : I → (X ⟶ Y)) (g : A ⟶ B) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL (∑ i, f i) g = ∑ i,
      partialComposition.tensorHom partitionFunction traceFolds cylinders hL (f i) g :=
  map_sum ((partialComposition.tensorHomLinear partitionFunction traceFolds cylinders hL).flip g) f Finset.univ

theorem tensorHom_sum_right {I : Type*} [Fintype I] (f : X ⟶ Y) (g : I → (A ⟶ B)) :
    partialComposition.tensorHom partitionFunction traceFolds cylinders hL f (∑ i, g i) = ∑ i,
      partialComposition.tensorHom partitionFunction traceFolds cylinders hL f (g i) :=
  map_sum (partialComposition.tensorHomLinear partitionFunction traceFolds cylinders hL f) g Finset.univ

/-- Tensoring two isomorphisms of projection objects. -/
def tensorIso (e : X ≅ Y) (v : A ≅ B) :
    partialComposition.tensorObj partitionFunction traceFolds cylinders hL X A ≅ partialComposition.tensorObj
      partitionFunction traceFolds cylinders hL Y B where
  hom := partialComposition.tensorHom partitionFunction traceFolds cylinders hL e.hom v.hom
  inv := partialComposition.tensorHom partitionFunction traceFolds cylinders hL e.inv v.inv
  hom_inv_id := by rw [← partialComposition.tensorHom_comp, e.hom_inv_id, v.hom_inv_id, partialComposition.tensorHom_id]
  inv_hom_id := by rw [← partialComposition.tensorHom_comp, e.inv_hom_id, v.inv_hom_id, partialComposition.tensorHom_id]

theorem tensorIso_unitary (e : X ≅ Y) (v : A ≅ B)
    (he : e.inv = imageDagger partitionFunction traceFolds e.hom) (hv : v.inv =
      imageDagger partitionFunction traceFolds v.hom) :
    (partialComposition.tensorIso partitionFunction traceFolds cylinders hL e v).inv =
      imageDagger partitionFunction traceFolds (partialComposition.tensorIso partitionFunction traceFolds
        cylinders hL e v).hom := by
  change partialComposition.tensorHom partitionFunction traceFolds cylinders hL e.inv v.inv =
    imageDagger partitionFunction traceFolds (partialComposition.tensorHom partitionFunction traceFolds
      cylinders hL e.hom v.hom)
  rw [he, hv, partialComposition.tensorHom_dagger]

end Wormholes.TracePairingData.TensorData.PartialComposition
