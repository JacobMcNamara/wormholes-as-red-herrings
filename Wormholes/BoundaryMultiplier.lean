module

public import Wormholes.BoundaryOperators
public import Wormholes.FrontNaturality
public import Wormholes.ProductLaws
public import Wormholes.VonNeumannDagger

/-!
# Boundary identifications as unitary double-commutant arrows

The adjoint of the relabeling family is its inverse at every incoming
boundary. To compare a paired relabeling with the product of its factors,
it suffices to compare their values on positive cylinders. This avoids any
assumption that arbitrary bordisms are sums of disjoint unions.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets}
  {A B C E : Obj}

/-- A right-linear family is determined by its action on positive
cylinders at the source. -/
theorem inBicommutant_ext_cyl (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) (cylinders : bordisms.CylinderSemigroup)
    {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A B}
      (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hW : InBicommutant partitionFunction
      traceFolds leftFamily₂)
    (he : ∀ t, 0 < t → leftFamily₁ A (bordisms.ket partitionFunction (cylinders.cyl A t)) =
      leftFamily₂ A (bordisms.ket partitionFunction (cylinders.cyl A t))) :
    leftFamily₁ = leftFamily₂ := by
  funext X
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction X A).dense_span_ket
  rintro _ ⟨f, rfl⟩
  change leftFamily₁ X (bordisms.ket partitionFunction f) = leftFamily₂ X (bordisms.ket partitionFunction f)
  obtain ⟨t, ht, g, rfl⟩ := cylinders.cut f
  rw [← compose_ket partitionFunction traceFolds, multiplier_compose partitionFunction traceFolds hT,
    multiplier_compose partitionFunction traceFolds hW, he t ht]

namespace TensorData.PartialComposition

variable (partialComposition : disjointUnion.PartialComposition) (partitionFunction :
  PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders : bordisms.CylinderSemigroup)
  (gl : partialComposition.Gluing) {W X Y W' X' Y' : CBUvN bordisms partitionFunction traceFolds}

/-- The leg product as an arrow between objects of the double commutant. -/
def vNTensorMap (f : W ⟶ X) (g : W' ⟶ X') :
    (⟨disjointUnion.obj W.obj W'.obj⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶
      ⟨disjointUnion.obj X.obj X'.obj⟩ :=
  ⟨partialComposition.product partitionFunction f.val g.val, partialComposition.product_inBicommutant
    partitionFunction traceFolds cylinders gl f.property g.property⟩

@[simp]
theorem vNTensorMap_val (f : W ⟶ X) (g : W' ⟶ X') :
    (partialComposition.vNTensorMap partitionFunction traceFolds cylinders gl f g).val =
      partialComposition.product partitionFunction f.val g.val := rfl

theorem vNTensorMap_id (W W' : CBUvN bordisms partitionFunction traceFolds) :
    partialComposition.vNTensorMap partitionFunction traceFolds cylinders gl (𝟙 W) (𝟙 W') = 𝟙 _ :=
  Subtype.ext (partialComposition.product_id partitionFunction W.obj W'.obj)

theorem vNTensorMap_comp (f : W ⟶ X) (g : W' ⟶ X') (a : X ⟶ Y) (b : X' ⟶ Y') :
    partialComposition.vNTensorMap partitionFunction traceFolds cylinders gl (f ≫ a) (g ≫ b) =
      partialComposition.vNTensorMap partitionFunction traceFolds cylinders gl f g ≫
        partialComposition.vNTensorMap partitionFunction traceFolds cylinders gl a b :=
  Subtype.ext (partialComposition.product_comp partitionFunction traceFolds cylinders gl a.val g.val f.property
    b.property)

theorem vNTensorMap_dagger (f : W ⟶ X) (g : W' ⟶ X') :
    partialComposition.vNTensorMap partitionFunction traceFolds cylinders gl (vNDagger partitionFunction
      traceFolds f) (vNDagger partitionFunction traceFolds g) =
      vNDagger partitionFunction traceFolds (partialComposition.vNTensorMap partitionFunction traceFolds
        cylinders gl f g) :=
  Subtype.ext (partialComposition.product_adjoint partitionFunction traceFolds cylinders gl f.property
    g.property)

/-- Isomorphisms tensor by taking the product of the two forward arrows
and the product of their inverses. -/
def vNTensorMapIso (f : W ≅ X) (g : W' ≅ X') :
    (⟨disjointUnion.obj W.obj W'.obj⟩ : CBUvN bordisms partitionFunction traceFolds) ≅ ⟨disjointUnion.obj
      X.obj X'.obj⟩ where
  hom := partialComposition.vNTensorMap partitionFunction traceFolds cylinders gl f.hom g.hom
  inv := partialComposition.vNTensorMap partitionFunction traceFolds cylinders gl f.inv g.inv
  hom_inv_id := by
    rw [← partialComposition.vNTensorMap_comp, f.hom_inv_id, g.hom_inv_id, partialComposition.vNTensorMap_id]
  inv_hom_id := by
    rw [← partialComposition.vNTensorMap_comp, f.inv_hom_id, g.inv_hom_id, partialComposition.vNTensorMap_id]

end TensorData.PartialComposition

namespace BoundaryOps.KetBoundaryIsos

variable (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
  (gluing : boundaryOps.Gluing) (traceFolds : bordisms.TraceFolds)

theorem postFamily_adjoint_apply (u : boundaryOps.Iso A B) (X : Obj) (x : bordisms.HSHom partitionFunction X B) :
    leftFamilyAdjoint partitionFunction (ketBoundaryIsos.postFamily partitionFunction u) X x =
      (ketBoundaryIsos.postUnitary partitionFunction X u).symm x :=
  DFunLike.congr_fun (ketBoundaryIsos.postUnitary partitionFunction X u).adjoint_eq_symm x

theorem postFamily_adjoint_comp (u : boundaryOps.Iso A B) :
    (fun X => (leftFamilyAdjoint partitionFunction (ketBoundaryIsos.postFamily partitionFunction u) X).comp
      (ketBoundaryIsos.postFamily partitionFunction u X)) =
      fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X A) := by
  funext X
  ext x
  rw [ContinuousLinearMap.comp_apply, ketBoundaryIsos.postFamily_adjoint_apply, ketBoundaryIsos.postFamily_apply,
    LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.id_apply]

theorem postFamily_comp_adjoint (u : boundaryOps.Iso A B) :
    (fun X => (ketBoundaryIsos.postFamily partitionFunction u X).comp (leftFamilyAdjoint partitionFunction
      (ketBoundaryIsos.postFamily partitionFunction u) X)) =
      fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X B) := by
  funext X
  ext x
  rw [ContinuousLinearMap.comp_apply, ketBoundaryIsos.postFamily_apply, ketBoundaryIsos.postFamily_adjoint_apply,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.id_apply]

theorem postFamily_ident (postLaws : boundaryOps.PostLaws) (A : Obj) :
    ketBoundaryIsos.postFamily partitionFunction (boundaryOps.ident A) = fun X => ContinuousLinearMap.id ℂ
      (bordisms.HSHom partitionFunction X A) := by
  funext X
  exact ContinuousLinearMap.ext (ketBoundaryIsos.postUnitary_id partitionFunction (boundaryOps.ident A)
    postLaws.ident)

theorem postFamily_comp (postLaws : boundaryOps.PostLaws) (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) :
    ketBoundaryIsos.postFamily partitionFunction (boundaryOps.comp u v) = fun X =>
      (ketBoundaryIsos.postFamily partitionFunction u X).comp (ketBoundaryIsos.postFamily partitionFunction
      v X) := by
  funext X
  exact ContinuousLinearMap.ext (ketBoundaryIsos.postUnitary_mul partitionFunction u v _ (postLaws.comp u v))

include gluing traceFolds in
/-- The product of relabeling families agrees with the boundary pair,
for any compatible choice of partial duality maps. -/
theorem postFamily_pair_of_gluing (postLaws : boundaryOps.PostLaws) (partialComposition :
    disjointUnion.PartialComposition) (gl : partialComposition.Gluing)
    (hcyl : ∀ A C t, 0 < t → cylinders.cyl (disjointUnion.obj A C) t = disjointUnion.pair (cylinders.cyl A t)
      (cylinders.cyl C t))
    (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E) :
    ketBoundaryIsos.postFamily partitionFunction (boundaryOps.pair u v) =
      partialComposition.product partitionFunction (ketBoundaryIsos.postFamily partitionFunction u)
      (ketBoundaryIsos.postFamily partitionFunction v) := by
  have hu := ketBoundaryIsos.postFamily_mem partitionFunction gluing traceFolds u
  have hv := ketBoundaryIsos.postFamily_mem partitionFunction gluing traceFolds v
  apply inBicommutant_ext_cyl partitionFunction traceFolds cylinders (ketBoundaryIsos.postFamily_mem
    partitionFunction gluing traceFolds _)
    (partialComposition.product_inBicommutant partitionFunction traceFolds cylinders gl hu hv)
  intro t ht
  rw [hcyl A C t ht, ← disjointUnion.tensor_ket, partialComposition.product_tensor partitionFunction traceFolds
    cylinders gl hu hv]
  exact ketBoundaryIsos.postUnitary_tensor partitionFunction u v (postLaws.pair u v) _ _

include traceFolds in
theorem postFamily_pair (postLaws : boundaryOps.PostLaws) (h : ketBoundaryIsos.Coherent gluing)
    (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E) :
    ketBoundaryIsos.postFamily partitionFunction (boundaryOps.pair u v) =
      ketBoundaryIsos.partialComposition.product partitionFunction (ketBoundaryIsos.postFamily
        partitionFunction u) (ketBoundaryIsos.postFamily partitionFunction v) :=
  ketBoundaryIsos.postFamily_pair_of_gluing partitionFunction gluing traceFolds postLaws
    ketBoundaryIsos.partialComposition h.gluing h.cylinder u v

/-- The arrow in the regular double commutant associated to an identification. -/
def postArrow (u : boundaryOps.Iso A B) : (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶ ⟨B⟩ :=
  ⟨ketBoundaryIsos.postFamily partitionFunction u, ketBoundaryIsos.postFamily_mem partitionFunction gluing
    traceFolds u⟩

@[simp]
theorem postArrow_val (u : boundaryOps.Iso A B) : (ketBoundaryIsos.postArrow partitionFunction gluing
    traceFolds u).val = ketBoundaryIsos.postFamily partitionFunction u := rfl

/-- A unitary boundary identification induces a unitary isomorphism in
𝒞_BU^vN. Its inverse is its dagger. -/
def postIso (u : boundaryOps.Iso A B) : (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds) ≅ ⟨B⟩ where
  hom := ketBoundaryIsos.postArrow partitionFunction gluing traceFolds u
  inv := vNDagger partitionFunction traceFolds (ketBoundaryIsos.postArrow partitionFunction gluing traceFolds u)
  hom_inv_id := Subtype.ext (ketBoundaryIsos.postFamily_adjoint_comp partitionFunction u)
  inv_hom_id := Subtype.ext (ketBoundaryIsos.postFamily_comp_adjoint partitionFunction u)

@[simp]
theorem postIso_hom (u : boundaryOps.Iso A B) :
    (ketBoundaryIsos.postIso partitionFunction gluing traceFolds u).hom =
      ketBoundaryIsos.postArrow partitionFunction gluing traceFolds u := rfl

theorem postIso_unitary (u : boundaryOps.Iso A B) :
    (ketBoundaryIsos.postIso partitionFunction gluing traceFolds u).inv = vNDagger partitionFunction traceFolds
      (ketBoundaryIsos.postIso partitionFunction gluing traceFolds u).hom := rfl

theorem postArrow_ident (postLaws : boundaryOps.PostLaws) (A : Obj) :
    ketBoundaryIsos.postArrow partitionFunction gluing traceFolds (boundaryOps.ident A) = 𝟙 _ :=
  Subtype.ext (ketBoundaryIsos.postFamily_ident partitionFunction postLaws A)

theorem postArrow_comp (postLaws : boundaryOps.PostLaws) (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) :
    ketBoundaryIsos.postArrow partitionFunction gluing traceFolds (boundaryOps.comp u v) =
      ketBoundaryIsos.postArrow partitionFunction gluing traceFolds v ≫
      ketBoundaryIsos.postArrow partitionFunction gluing traceFolds u :=
  Subtype.ext (ketBoundaryIsos.postFamily_comp partitionFunction postLaws u v)

theorem postArrow_pair (postLaws : boundaryOps.PostLaws) (h : ketBoundaryIsos.Coherent gluing)
    (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E) :
    ketBoundaryIsos.postArrow partitionFunction gluing traceFolds (boundaryOps.pair u v) =
      ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders h.gluing
        (ketBoundaryIsos.postArrow partitionFunction gluing traceFolds u)
        (ketBoundaryIsos.postArrow partitionFunction gluing traceFolds v) :=
  Subtype.ext (ketBoundaryIsos.postFamily_pair partitionFunction gluing traceFolds postLaws h u v)

theorem postIso_ident (postLaws : boundaryOps.PostLaws) (A : Obj) :
    ketBoundaryIsos.postIso partitionFunction gluing traceFolds (boundaryOps.ident A) = Iso.refl _ :=
  Iso.ext (ketBoundaryIsos.postArrow_ident partitionFunction gluing traceFolds postLaws A)

theorem postIso_comp (postLaws : boundaryOps.PostLaws) (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) :
    ketBoundaryIsos.postIso partitionFunction gluing traceFolds (boundaryOps.comp u v) =
      ketBoundaryIsos.postIso partitionFunction gluing traceFolds v ≪≫ ketBoundaryIsos.postIso
      partitionFunction gluing traceFolds u :=
  Iso.ext (ketBoundaryIsos.postArrow_comp partitionFunction gluing traceFolds postLaws u v)

theorem postIso_pair (postLaws : boundaryOps.PostLaws) (h : ketBoundaryIsos.Coherent gluing)
    (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E) :
    ketBoundaryIsos.postIso partitionFunction gluing traceFolds (boundaryOps.pair u v) =
      ketBoundaryIsos.partialComposition.vNTensorMapIso partitionFunction traceFolds cylinders h.gluing
        (ketBoundaryIsos.postIso partitionFunction gluing traceFolds u)
        (ketBoundaryIsos.postIso partitionFunction gluing traceFolds v) :=
  Iso.ext (ketBoundaryIsos.postArrow_pair partitionFunction gluing traceFolds postLaws h u v)

end BoundaryOps.KetBoundaryIsos
end Wormholes.TracePairingData
