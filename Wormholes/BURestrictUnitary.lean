module

public import Wormholes.BUCauchyCompletion

/-!
# Restricting a unitary to two projection images

A unitary intertwining the supports induces a unitary between their
images. In a square of supported arrows the extra support projections
cancel, so naturality of the ambient unitaries descends to the images.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}
  (v : X.ambient ⟶ Y.ambient)
  (hv : v ≫ BUSum.dagger v = 𝟙 X.ambient)
  (hv' : BUSum.dagger v ≫ v = 𝟙 Y.ambient)
  (hp : X.projector ≫ v = v ≫ Y.projector)

/-- Restrict an ambient unitary mapping one support to the other. -/
def restrictUnitary : X ≅ Y := by
  let f : X ⟶ Y := ⟨X.projector ≫ v, by rw [← Category.assoc, X.idempotent],
    by rw [Category.assoc, ← hp, ← Category.assoc, X.idempotent]⟩
  refine ⟨f, dagger f, ?_, ?_⟩
  · apply hom_ext
    change (X.projector ≫ v) ≫ BUSum.dagger (X.projector ≫ v) = X.projector
    rw [BUSum.dagger_comp, X.self, Category.assoc, ← Category.assoc v, hv,
      Category.id_comp, X.idempotent]
  · apply hom_ext
    change BUSum.dagger (X.projector ≫ v) ≫ X.projector ≫ v = Y.projector
    rw [BUSum.dagger_comp, X.self, Category.assoc, ← Category.assoc X.projector,
      X.idempotent, hp, ← Category.assoc, hv', Category.id_comp]

@[simp] theorem restrictUnitary_hom_val :
    (restrictUnitary v hv hv' hp).hom.val = X.projector ≫ v := rfl

@[simp] theorem restrictUnitary_inv_val :
    (restrictUnitary v hv hv' hp).inv.val = BUSum.dagger v ≫ X.projector := by
  change BUSum.dagger (X.projector ≫ v) = _
  rw [BUSum.dagger_comp, X.self]

theorem restrictUnitary_unitary :
    (restrictUnitary v hv hv' hp).inv = dagger (restrictUnitary v hv hv' hp).hom := rfl

theorem restrictUnitary_hom_dagger :
    (restrictUnitary v hv hv' hp).hom ≫ dagger (restrictUnitary v hv hv' hp).hom = 𝟙 X :=
  (restrictUnitary v hv hv' hp).hom_inv_id

theorem restrictUnitary_dagger_hom :
    dagger (restrictUnitary v hv hv' hp).hom ≫ (restrictUnitary v hv hv' hp).hom = 𝟙 Y :=
  (restrictUnitary v hv hv' hp).inv_hom_id

theorem restrictUnitary_hom_comp_val (g : Y ⟶ Y') :
    ((restrictUnitary v hv hv' hp).hom ≫ g).val = v ≫ g.val := by
  rw [comp_val, restrictUnitary_hom_val, hp, Category.assoc, source_support]

theorem comp_restrictUnitary_hom_val (f : X' ⟶ X) :
    (f ≫ (restrictUnitary v hv hv' hp).hom).val = f.val ≫ v := by
  rw [comp_val, restrictUnitary_hom_val, ← Category.assoc, target_support]

/-- An ambient commutative square restricts to the projection images. -/
theorem restrictUnitary_natural (w : X'.ambient ⟶ Y'.ambient)
    (hw : w ≫ BUSum.dagger w = 𝟙 X'.ambient)
    (hw' : BUSum.dagger w ≫ w = 𝟙 Y'.ambient)
    (hq : X'.projector ≫ w = w ≫ Y'.projector)
    (f : X ⟶ X') (g : Y ⟶ Y') (h : f.val ≫ w = v ≫ g.val) :
    f ≫ (restrictUnitary w hw hw' hq).hom = (restrictUnitary v hv hv' hp).hom ≫ g := by
  apply hom_ext
  rw [comp_restrictUnitary_hom_val, restrictUnitary_hom_comp_val, h]

end Wormholes.TracePairingData.CBU
