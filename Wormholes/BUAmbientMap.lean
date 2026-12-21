module

public import Wormholes.BURestrictUnitary
public import Wormholes.BUTensorCorner

/-!
# Descending equations from Hilbert sums to their projection images

An ambient operator can represent the given supported arrow by restriction
at either endpoint. These two identities compose, tensor and pass to
inverses. An equality of ambient composites then gives the corresponding
equality on projection images.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

/-- Both restrictions of an ambient operator give the specified arrow. -/
structure AmbientMap (f : X ⟶ Y) (v : X.ambient ⟶ Y.ambient) : Prop where
  src : f.val = X.projector ≫ v
  tgt : f.val = v ≫ Y.projector

namespace AmbientMap

variable {f : X ⟶ Y} {v : X.ambient ⟶ Y.ambient}

theorem id (X : CBU.{w} bordisms partitionFunction traceFolds) : AmbientMap (𝟙 X) (𝟙 X.ambient) :=
  ⟨(Category.comp_id X.projector).symm, (Category.id_comp X.projector).symm⟩

theorem comp {g : Y ⟶ V} {w : Y.ambient ⟶ V.ambient}
    (hf : AmbientMap f v) (hg : AmbientMap g w) :
    AmbientMap (f ≫ g) (v ≫ w) where
  src := by rw [comp_val, hg.src, ← Category.assoc, target_support, hf.src, Category.assoc]
  tgt := by rw [comp_val, hf.tgt, Category.assoc, source_support, hg.tgt, Category.assoc]

theorem tensor {g : X' ⟶ Y'} {w : X'.ambient ⟶ Y'.ambient} {disjointUnion : bordisms.TensorData}
    (hf : AmbientMap f v) (hg : AmbientMap g w)
    (partialComposition : disjointUnion.PartialComposition) (cylinders : bordisms.CylinderSemigroup)
      (gluing : partialComposition.Gluing) :
    AmbientMap (tensorMap partialComposition cylinders gluing f g) (BUSum.tensorMap partialComposition
      cylinders gluing v w) where
  src := by
    rw [tensorMap_val, hf.src, hg.src]
    exact BUSum.tensorMap_comp partialComposition cylinders gluing X.projector X'.projector v w
  tgt := by
    rw [tensorMap_val, hf.tgt, hg.tgt]
    exact BUSum.tensorMap_comp partialComposition cylinders gluing v w Y.projector Y'.projector

theorem eq {g : X ⟶ Y} {w : X.ambient ⟶ Y.ambient}
    (hf : AmbientMap f v) (hg : AmbientMap g w) (h : v = w) : f = g := by
  apply hom_ext
  rw [hf.src, hg.src, h]

theorem restrict (v : X.ambient ⟶ Y.ambient)
    (hv : v ≫ BUSum.dagger v = 𝟙 X.ambient) (hv' : BUSum.dagger v ≫ v = 𝟙 Y.ambient)
    (hp : X.projector ≫ v = v ≫ Y.projector) :
    AmbientMap (restrictUnitary v hv hv' hp).hom v := ⟨rfl, hp⟩

theorem dagger (hf : AmbientMap f v) : AmbientMap (CBU.dagger f) (BUSum.dagger v) where
  src := by rw [dagger_val, hf.tgt, BUSum.dagger_comp, Y.self]
  tgt := by rw [dagger_val, hf.src, BUSum.dagger_comp, X.self]

/-- The inverse comparison only uses the two inverse equations on the
ambient operators, without any requirement that the isomorphism be unitary. -/
theorem inv {e : X ≅ Y} (hf : AmbientMap e.hom v) {w : Y.ambient ⟶ X.ambient}
    (hvw : v ≫ w = 𝟙 X.ambient) (hwv : w ≫ v = 𝟙 Y.ambient) : AmbientMap e.inv w where
  src := by
    have h := congrArg (fun k : Y ⟶ Y => k.val) e.inv_hom_id
    change (e.inv ≫ e.hom).val = Y.projector at h
    rw [comp_val, hf.src, ← Category.assoc, target_support] at h
    rw [← h, Category.assoc, hvw, Category.comp_id]
  tgt := by
    have h := congrArg (fun k : X ⟶ X => k.val) e.hom_inv_id
    change (e.hom ≫ e.inv).val = X.projector at h
    rw [comp_val, hf.tgt, Category.assoc, source_support] at h
    rw [← h, ← Category.assoc, hwv, Category.id_comp]

end AmbientMap
end Wormholes.TracePairingData.CBU
