module

public import WStar.Generation
public import WStar.TensorNormal

/-!
# Testing identities on tensor products of generators

A normal dagger functor takes the arrows from the original subcategory
to a jointly epimorphic family. In a W*-tensor category the same test
can be applied in successive variables.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace WStar

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D] [∀ X Y : D, Norm (X ⟶ Y)]
  {I : A ⥤ C} {H : C ⥤ D} [H.Additive] [H.PreservesDagger]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  (g : Generates.{w} I) (h : preduals₁.Normal preduals₂ H)

include g h in
theorem Generates.image_ext (X : C) {Y : D} {a b : H.obj X ⟶ Y}
    (p : ∀ V (f : I.obj V ⟶ X), H.map f ≫ a = H.map f ≫ b) : a = b := by
  obtain ⟨R⟩ := g X
  exact R.hom_ext h (fun i => p (R.label i) _)

variable [MonoidalCategory D]

/-- Normal tensor products respecting adjoints. -/
structure Presentation.TensorAction (preduals₂ : Presentation D) : Prop extends preduals₂.TensorNormal where
  adjoint : ∀ {X Y Z T : D} (f : X ⟶ Y) (r : Z ⟶ T),
    dagger (f ⊗ₘ r) = dagger f ⊗ₘ dagger r

variable [MonoidalPreadditive D] (t : preduals₂.TensorAction)

include g h t

/-- Joint separation for two variables, still valid after a further normal functor. -/
theorem Generates.tensor_ext_map {L : D ⥤ D} [L.Additive] [L.PreservesDagger]
    (hl : preduals₂.Normal preduals₂ L) (X Y : C) {Z : D}
    {a b : L.obj (H.obj X ⊗ H.obj Y) ⟶ Z}
    (p : ∀ V W (f : I.obj V ⟶ X) (r : I.obj W ⟶ Y),
      L.map (H.map f ⊗ₘ H.map r) ≫ a = L.map (H.map f ⊗ₘ H.map r) ≫ b) :
    a = b := by
  let := preservesDagger_tensorRight t.adjoint (H.obj Y)
  apply g.image_ext (hl.comp ((t.right (H.obj Y)).comp h)) X
  intro V f
  let := preservesDagger_tensorLeft t.adjoint (H.obj (I.obj V))
  apply g.image_ext (hl.comp ((t.left (H.obj (I.obj V))).comp h)) Y
  intro W r
  change L.map (H.obj (I.obj V) ◁ H.map r) ≫ L.map (H.map f ▷ H.obj Y) ≫ a =
    L.map (H.obj (I.obj V) ◁ H.map r) ≫ L.map (H.map f ▷ H.obj Y) ≫ b
  rw [← Category.assoc, ← Category.assoc, ← L.map_comp, ← tensorHom_def']
  exact p V W f r

theorem Generates.tensor_ext (X Y : C) {Z : D}
    {a b : H.obj X ⊗ H.obj Y ⟶ Z}
    (p : ∀ V W (f : I.obj V ⟶ X) (r : I.obj W ⟶ Y),
      (H.map f ⊗ₘ H.map r) ≫ a = (H.map f ⊗ₘ H.map r) ≫ b) : a = b :=
  g.tensor_ext_map h t (L := 𝟭 D) (fun _ _ => continuous_id.congr fun φ =>
    ((preduals₂.hom _ _).weak.apply_symm_apply φ).symm) X Y p

theorem Generates.triple_ext (X Y Z : C) {T : D}
    {a b : (H.obj X ⊗ H.obj Y) ⊗ H.obj Z ⟶ T}
    (p : ∀ U V W (f : I.obj U ⟶ X) (r : I.obj V ⟶ Y) (s : I.obj W ⟶ Z),
      ((H.map f ⊗ₘ H.map r) ⊗ₘ H.map s) ≫ a =
      ((H.map f ⊗ₘ H.map r) ⊗ₘ H.map s) ≫ b) : a = b := by
  let := preservesDagger_tensorRight t.adjoint (H.obj Z)
  apply g.tensor_ext_map h t (t.right (H.obj Z)) X Y
  intro U V f r
  let W := H.obj (I.obj U) ⊗ H.obj (I.obj V)
  let := preservesDagger_tensorLeft t.adjoint W
  apply g.image_ext ((t.left W).comp h) Z
  intro L s
  change W ◁ H.map s ≫ (H.map f ⊗ₘ H.map r) ▷ H.obj Z ≫ a =
    W ◁ H.map s ≫ (H.map f ⊗ₘ H.map r) ▷ H.obj Z ≫ b
  rw [← Category.assoc, ← Category.assoc, ← tensorHom_def']
  exact p U V L f r s

end WStar
