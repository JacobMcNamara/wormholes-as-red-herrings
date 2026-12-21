module

public import Wormholes.GermSpacetimeBoundaryIdentifications
public import Wormholes.SpatialForgetArrowOfTime

/-!
# Changing a boundary identification

Permuting components and precomposing with isomorphisms of
germs preserves embeddedness and the union of the images. This
also applies to the identification of underlying germs when
the arrow of time is reversed.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Set CategoryTheory
open StructuredRegion Outward

universe u v h w z
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {A B : Boundary.{z} N} {U V W : StructuredRegion action}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B U}

private theorem point_iso_injective (v : V ≅ W) :
    Function.Injective (Region.point v.hom.val) := by
  have hl : Function.LeftInverse (Region.point v.inv.val) (Region.point v.hom.val) := by
    intro x
    rw [← Region.point_comp, ← comp_val, v.hom_inv_id, id_val, Region.point_id]
  exact hl.injective

private theorem image_pre_iso (v : V ≅ W) (f : W ⟶ U) :
    Region.image (v.hom ≫ f).val = Region.image f.val := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨Region.point v.hom.val x,congrArg Subtype.val
      (Region.point_comp v.hom.val f.val x).symm⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨Region.point v.inv.val x,?_⟩
    dsimp only
    rw [← Region.point_comp, ← comp_val, v.inv_hom_id_assoc]

private theorem embedded_relabel (e : A.Index ≃ B.Index)
    (v : ∀ i, Φ.obj (A.piece i) ≅ Φ.obj (B.piece (e i)))
    (he : ∀ i, a i = (v i).hom ≫ b (e i)) (hb : Embedded b) : Embedded a := by
  constructor
  · intro i
    rw [he, comp_val]
    intro x y hxy
    rw [Region.point_comp, Region.point_comp] at hxy
    exact point_iso_injective (v i) (hb.1 _ hxy)
  · intro i j hij
    rw [he,he,image_pre_iso,image_pre_iso]
    exact hb.2 (e.injective.ne hij)

private theorem componentImages_relabel (e : A.Index ≃ B.Index)
    (v : ∀ i, Φ.obj (A.piece i) ≅ Φ.obj (B.piece (e i)))
    (he : ∀ i, a i = (v i).hom ≫ b (e i)) : componentImages a = componentImages b := by
  refine Eq.trans ?_ (e.surjective.iUnion_comp (fun j => Region.image (b j).val))
  apply iUnion_congr
  intro i
  rw [he,image_pre_iso]

theorem Embedded.pull (u : A ⟶ B) (hb : Embedded b) :
    Embedded (Outward.ComponentMaps.pull Φ u b) :=
  embedded_relabel (A := A) u.indexEquiv (fun i => Φ.mapIso (u.onPiece i)) (fun _ => rfl) hb

theorem componentImages_pull (u : A ⟶ B) (b : ComponentMaps Φ B U) :
    componentImages (Outward.ComponentMaps.pull Φ u b) = componentImages b :=
  componentImages_relabel u.indexEquiv (fun i => Φ.mapIso (u.onPiece i)) (fun _ => rfl)

variable {hermitianData : Boundary.HermitianData N} (I : Outward.ForgetArrowOfTime hermitianData Φ)

theorem embedded_incoming_iff (a : ComponentMaps Φ A U) :
    Embedded (I.incoming a) ↔ Embedded a := by
  constructor
  · intro h
    rw [← I.out_in a]
    exact embedded_relabel (A := A) (B := hermitianData.dual A) (Equiv.refl A.Index)
      (fun i => (I.underlyingIso.app (A.piece i)).symm) (fun _ => rfl) h
  · exact embedded_relabel (A := hermitianData.dual A) (B := A) (Equiv.refl A.Index)
      (fun i => I.underlyingIso.app (A.piece i)) (fun _ => rfl)

theorem componentImages_incoming (a : ComponentMaps Φ A U) : componentImages (I.incoming a) =
    componentImages a :=
  componentImages_relabel (A := hermitianData.dual A) (B := A) (Equiv.refl A.Index)
    (fun i => I.underlyingIso.app (A.piece i)) (fun _ => rfl)

end Wormholes.Spatial.Germ.Spacetime
