module

public import WStar.ExtensionComparison

/-!
# Extending unitary natural transformations from a generating subcategory

Use one restriction as common source for the two extensions.
The generating family determines the result among all natural maps.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.Generates

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
  [DaggerCategory A] [DaggerCategory C] [DaggerCategory D]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {H K : C ⥤ D} [H.Additive] [H.Linear ℂ] [H.PreservesDagger]
  [K.Additive] [K.Linear ℂ] [K.PreservesDagger]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  (g : Generates.{w} I) (h : preduals₁.Normal preduals₂ H) (k : preduals₁.Normal preduals₂ K)

include g h k

/-- Extension of a unitary natural isomorphism on the fully faithful image. -/
theorem extend_unitary (e : I ⋙ H ≅ I ⋙ K) (he : ∀ X, IsUnitary (e.hom.app X)) :
    ∃! t : H ≅ K, (∀ X, IsUnitary (t.hom.app X)) ∧
      ∀ X, t.hom.app (I.obj X) = e.hom.app X := by
  let E : Extension preduals₁ preduals₂ I (I ⋙ H) := {
    functor := H
    normal := h
    restriction := Iso.refl _
    unitary := fun _ => IsUnitary.id _ }
  let otherExtension : Extension preduals₁ preduals₂ I (I ⋙ H) := {
    functor := K
    normal := k
    restriction := e
    unitary := he }
  have eq (X : A) : (E.comparison otherExtension g).hom.app (I.obj X) = e.hom.app X :=
    (Category.id_comp _).symm.trans (E.comparison_restriction otherExtension g X)
  refine ⟨E.comparison otherExtension g, ⟨E.comparison_unitary otherExtension g, eq⟩, ?_⟩
  intro t ht
  apply Iso.ext
  exact g.nat_ext h (fun X => (ht.2 X).trans (eq X).symm)

/-- An equivalent componentwise test, without any choice of inverse. -/
theorem extend_components (u : ∀ X, H.obj (I.obj X) ⟶ K.obj (I.obj X))
    (hu : ∀ X, IsUnitary (u X))
    (hn : ∀ {X Y} (f : X ⟶ Y), H.map (I.map f) ≫ u Y = u X ≫ K.map (I.map f)) :
    ∃! t : H ≅ K, (∀ X, IsUnitary (t.hom.app X)) ∧
      ∀ X, t.hom.app (I.obj X) = u X := by
  let e : I ⋙ H ≅ I ⋙ K :=
    NatIso.ofComponents (fun X => (hu X).toIso) (by
      intro X Y f
      simp only [IsUnitary.toIso_hom]
      exact hn f)
  have eq (X : A) : e.hom.app X = u X := (hu X).toIso_hom
  have result := g.extend_unitary h k e (fun X => (eq X).symm ▸ hu X)
  simpa only [eq] using result

end WStar.Generates
