module

public import WStar.Projection
public import WStar.OrthogonalSum

/-!
# Orthogonal sums in the dagger Karoubi envelope

To sum projection objects, take a sum of the underlying objects and
compress by a diagonal projection. The existence of this projection is a
separate input. It need not follow from a bare preadditive dagger category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Idempotents TauCeti

namespace WStar

universe w

/-- The object conditions for W*-Cauchy completeness, at a specified index
universe. These conditions make sense before choosing norms and preduals. -/
structure IsCauchyComplete (C : Type*) [Category* C] [Preadditive C] [DaggerCategory C] :
    Prop where
  sums (ι : Type w) (X : ι → C) : ∃ (S : C) (u : ∀ i, X i ⟶ S), IsOrthogonalSum u
  splits {X : C} (p : X ⟶ X) (hi : p ≫ p = p) (hs : dagger p = p) :
    ∃ (Y : C) (i : Y ⟶ X), i ≫ dagger i = 𝟙 Y ∧ dagger i ≫ i = p

namespace Projection

variable {C : Type*} [Category* C] [DaggerCategory C]
  {ι : Type*} (X : ι → Projection C) (S : Projection C)
  (u : ∀ i, (X i).obj.X ⟶ S.obj.X)
  (h : ∀ i, u i ≫ S.obj.p = (X i).obj.p ≫ u i)

/-- Compress an ambient inclusion to the given diagonal projection. -/
def sumInclusion (h : ∀ i, u i ≫ S.obj.p = (X i).obj.p ≫ u i) (i : ι) : X i ⟶ S :=
  ObjectProperty.homMk ⟨(X i).obj.p ≫ u i, by
    rw [Category.assoc (X i).obj.p (u i), h i, ← Category.assoc,
      (X i).obj.idem, ← Category.assoc, (X i).obj.idem]⟩

variable [Preadditive C]

/-- Compression by a diagonal projection preserves orthogonal sums.
Joint detection of arrows follows from the support equation. -/
theorem isOrthogonalSum (hu : IsOrthogonalSum u) :
    IsOrthogonalSum (sumInclusion X S u h) where
  isometry i := by
    apply ObjectProperty.hom_ext
    apply Karoubi.Hom.ext
    change ((X i).obj.p ≫ u i) ≫ dagger ((X i).obj.p ≫ u i) = (X i).obj.p
    rw [dagger_comp, self, Category.assoc, ← Category.assoc (u i), hu.isometry,
      Category.id_comp, (X i).obj.idem]
  orthogonal {i j} hij := by
    apply ObjectProperty.hom_ext
    apply Karoubi.Hom.ext
    change ((X i).obj.p ≫ u i) ≫ dagger ((X j).obj.p ≫ u j) = 0
    rw [dagger_comp, Category.assoc, ← Category.assoc (u i), hu.orthogonal hij]
    simp
  hom_ext {Z f g} he := by
    apply ObjectProperty.hom_ext
    apply Karoubi.Hom.ext
    apply hu.hom_ext
    intro i
    have eq := congrArg (fun k : X i ⟶ Z => k.hom.f) (he i)
    change ((X i).obj.p ≫ u i) ≫ f.hom.f = ((X i).obj.p ≫ u i) ≫ g.hom.f at eq
    rwa [← h i, Category.assoc, Category.assoc, Karoubi.p_comp, Karoubi.p_comp] at eq

/-- It suffices to realize sums of underlying objects with diagonal support.
The remaining projection splittings are automatic in the dagger envelope. -/
theorem isCauchyComplete
    (diag : ∀ (ι : Type w) (X : ι → Projection C),
      ∃ (S : Projection C) (u : ∀ i, (X i).obj.X ⟶ S.obj.X),
        IsOrthogonalSum u ∧ ∀ i, u i ≫ S.obj.p = (X i).obj.p ≫ u i) :
    WStar.IsCauchyComplete.{w} (Projection C) where
  sums ι X := by
    obtain ⟨S, u, hu, h⟩ := diag ι X
    exact ⟨S, _, isOrthogonalSum X S u h hu⟩
  splits := splits

end Projection
end WStar
