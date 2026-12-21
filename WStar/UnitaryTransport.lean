module

public import WStar.MonoidalTransport
public import WStar.CauchyEquivalence

/-!
# Unitarity of the transported symmetric monoidal structure

The tensor product transported from `C` to `D` sends `(X,Y)` to
`F (F⁻¹ X ⊗ F⁻¹ Y)`, where F⁻¹ is the chosen inverse equivalence.
The tensorator of `F` is
obtained by applying `F` to the tensor of the inverse units. In
particular all coherence maps and both tensorators are unitary for a
unitary dagger equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace WStar

/-- The structural isomorphisms of a unitary braided category. -/
structure UnitaryCoherence (C : Type*) [Category* C] [DaggerCategory C]
    [MonoidalCategory C] [BraidedCategory C] : Prop where
  left : ∀ X : C, IsUnitary (λ_ X).hom
  right : ∀ X : C, IsUnitary (ρ_ X).hom
  assoc : ∀ X Y Z : C, IsUnitary (α_ X Y Z).hom
  braid : ∀ X Y : C, IsUnitary (β_ X Y).hom

namespace UnitaryTransport

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [SymmetricCategory C] (e : C ≌ D)

theorem forward_unit :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    ε e.functor = 𝟙 (e.functor.obj (𝟙_ C)) := by
  let := Monoidal.transport e
  let := symmetric e
  let := forward e
  apply e.inverse.map_injective
  apply (cancel_mono (e.unitIso.inv.app (𝟙_ C))).mp
  have h := (Monoidal.equivalenceTransported e).symm.functor_map_ε_inverse_comp_counitIso_hom_app
  change e.inverse.map (ε e.functor) ≫ e.unitIso.inv.app (𝟙_ C) = e.unitIso.inv.app (𝟙_ C) at h
  rw [h]
  erw [e.inverse.map_id, Category.id_comp]

theorem forward_tensor (X Y : C) :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    μ e.functor X Y = e.functor.map (e.unitIso.inv.app X ⊗ₘ e.unitIso.inv.app Y) := by
  let := Monoidal.transport e
  let := symmetric e
  let := forward e
  apply e.inverse.map_injective
  apply (cancel_mono (e.unitIso.inv.app (X ⊗ Y))).mp
  have h := (Monoidal.equivalenceTransported e).symm.functor_map_μ_inverse_comp_counitIso_hom_app_tensor X Y
  change e.inverse.map (μ e.functor X Y) ≫ e.unitIso.inv.app (X ⊗ Y) =
    e.unitIso.inv.app _ ≫ (e.unitIso.inv.app X ⊗ₘ e.unitIso.inv.app Y) at h
  exact h.trans (e.unitIso.inv.naturality (e.unitIso.inv.app X ⊗ₘ e.unitIso.inv.app Y)).symm

theorem backward_unit :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := backward e
    ε e.inverse = e.unitIso.hom.app (𝟙_ C) := rfl

theorem backward_tensor (X Y : D) :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := backward e
    μ e.inverse X Y = e.unitIso.hom.app (e.inverse.obj X ⊗ e.inverse.obj Y) := rfl

variable [DaggerCategory C] (hu : ∀ X, e.unitIso.inv.app X = dagger (e.unitIso.hom.app X))

include hu in
omit [MonoidalCategory C] [SymmetricCategory C] in
private theorem unit (X : C) : IsUnitary (e.unitIso.hom.app X) :=
  (e.unitIso.app X).isUnitary_hom_iff.mpr (hu X).symm

include hu in
omit [MonoidalCategory C] [SymmetricCategory C] in
private theorem unit_inv (X : C) : IsUnitary (e.unitIso.inv.app X) := by
  rw [hu]
  exact (unit e hu X).dagger

include hu in
theorem backward_unitary :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := backward e
    IsUnitary (ε e.inverse) ∧ ∀ X Y, IsUnitary (μ e.inverse X Y) :=
  ⟨unit e hu _, fun _ _ => unit e hu _⟩

variable [DaggerCategory D] [e.functor.PreservesDagger]
  [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] {preduals : Presentation C}
  (tensorAction : preduals.TensorAction)

include hu tensorAction in
theorem forward_unitary :
    letI := Monoidal.transport e
    letI := symmetric e
    letI := forward e
    IsUnitary (ε e.functor) ∧ ∀ X Y, IsUnitary (μ e.functor X Y) := by
  let := Monoidal.transport e
  let := symmetric e
  let := forward e
  constructor
  · rw [forward_unit]
    exact IsUnitary.id _
  · intro X Y
    rw [forward_tensor]
    exact e.functor.map_isUnitary (isUnitary_tensorHom tensorAction.adjoint (unit_inv e hu X) (unit_inv e hu Y))

include hu tensorAction in
theorem coherence (hc : ∀ X, e.counitIso.inv.app X = dagger (e.counitIso.hom.app X))
    (u : UnitaryCoherence C) :
    letI := Monoidal.transport e
    letI := symmetric e
    UnitaryCoherence D := by
  let := Monoidal.transport e
  let := symmetric e
  have h (X : D) : IsUnitary (e.counitIso.hom.app X) :=
    (e.counitIso.app X).isUnitary_hom_iff.mpr (hc X).symm
  have l (X Y : C) : IsUnitary (X ◁ e.unitIso.inv.app Y) := by
    rw [← id_tensorHom]
    exact isUnitary_tensorHom tensorAction.adjoint (IsUnitary.id _) (unit_inv e hu _)
  have r (X Y : C) : IsUnitary (e.unitIso.inv.app X ▷ Y) := by
    rw [← tensorHom_id]
    exact isUnitary_tensorHom tensorAction.adjoint (unit_inv e hu _) (IsUnitary.id _)
  have m (X Y : C) : IsUnitary (X ◁ e.unitIso.hom.app Y) := by
    rw [← id_tensorHom]
    exact isUnitary_tensorHom tensorAction.adjoint (IsUnitary.id _) (unit e hu _)
  constructor
  · intro X
    exact (e.functor.map_isUnitary
      ((r (𝟙_ C) (e.inverse.obj X)).comp (u.left _))).comp (h X)
  · intro X
    exact (e.functor.map_isUnitary
      ((l (e.inverse.obj X) (𝟙_ C)).comp (u.right _))).comp (h X)
  · intro X Y Z
    exact e.functor.map_isUnitary
      ((r (e.inverse.obj X ⊗ e.inverse.obj Y) (e.inverse.obj Z)).comp
        ((u.assoc _ _ _).comp (m (e.inverse.obj X) (e.inverse.obj Y ⊗ e.inverse.obj Z))))
  · intro X Y
    exact e.functor.map_isUnitary (u.braid (e.inverse.obj X) (e.inverse.obj Y))

end UnitaryTransport
end WStar
