module

public import WStar.CauchyMap
public import WStar.Extension

/-!
# Realizing a given extension on resolutions

For an existing extension, normality preserves the chosen sums.
The unitary restriction identifies their summands with the prescribed
objects, and entrywise transport recovers the original arrow map.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.IsOrthogonalSum

variable {C : Type*} [Category* C] [Preadditive C] [DaggerCategory C]
  {ι : Type*} {X Y : ι → C} {S : C} {u : ∀ i, X i ⟶ S} (hu : IsOrthogonalSum u)

include hu in
theorem precompose (e : ∀ i, Y i ⟶ X i) (h : ∀ i, IsUnitary (e i)) :
    IsOrthogonalSum (fun i => e i ≫ u i) where
  isometry i := by
    rw [dagger_comp, Category.assoc, ← Category.assoc (u i), hu.isometry,
      Category.id_comp, (h i).hom_dagger_id]
  orthogonal {i j} hij := by
    rw [dagger_comp, Category.assoc, ← Category.assoc (u i), hu.orthogonal hij]
    simp
  hom_ext {Z f g} p := by
    apply hu.hom_ext
    intro i
    have k := congrArg (dagger (e i) ≫ ·) (p i)
    simpa only [Category.assoc, (h i).dagger_hom_id_assoc] using k

end WStar.IsOrthogonalSum

open CategoryTheory TauCeti

namespace WStar.Extension

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
  [DaggerCategory A] [DaggerCategory C] [DaggerCategory D]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {F : A ⥤ D} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D} {X Y Z : C}
  (E : Extension preduals₁ preduals₂ I F) (R : Resolution.{w} I X) (S : Resolution.{w} I Y)

local notation "adj" => TauCeti.dagger

/-- Use the existing functor on the entire sum, with its prescribed
unitary comparison on every summand. -/
abbrev sum : SumPair.{w} I F where
  Index := R.Index
  label := R.label
  src := R.sum
  tgt := E.functor.obj R.sum
  sourceInclusion := R.inclusion
  targetInclusion i := E.restriction.hom.app (R.label i) ≫ E.functor.map (R.inclusion i)
  hu := R.hu
  hv := (R.hu.map E.normal).precompose _ (fun i => E.unitary (R.label i))

theorem map_sum (f : R.sum ⟶ S.sum) :
    (E.sum R).map (E.sum S) preduals₂ f = E.functor.map f := by
  apply (E.sum R).hv.entry_ext (E.sum S).hv
  intro i j
  rw [SumPair.entry_map]
  let g := R.inclusion i ≫ f ≫ adj (S.inclusion j)
  change F.map (I.preimage (X := R.label i) (Y := S.label j) g) =
    (E.restriction.hom.app (R.label i) ≫ E.functor.map (R.inclusion i)) ≫
      E.functor.map f ≫ adj (E.restriction.hom.app (S.label j) ≫ E.functor.map (S.inclusion j))
  calc
    _ = (E.restriction.hom.app (R.label i) ≫ E.functor.map g) ≫
        adj (E.restriction.hom.app (S.label j)) := by
      rw [← E.natural_preimage, Category.assoc, (E.unitary _).hom_dagger_id, Category.comp_id]
    _ = _ := by simp only [g, Functor.map_comp, Functor.map_dagger, dagger_comp, Category.assoc]

/-- A resolution becomes a lift by applying the extension to its
isometric inclusion. -/
abbrev lift : CauchyLift.{w} I F preduals₂ X where
  sum := E.sum R
  sourceIsometry := R.isometry
  hr := R.hr
  obj := E.functor.obj X
  targetIsometry := E.functor.map R.isometry
  hs := by rw [← E.functor.map_dagger, ← E.functor.map_comp, R.hr, E.functor.map_id]
  support := by rw [E.map_sum, E.functor.map_comp, E.functor.map_dagger]

theorem map_lift (f : X ⟶ Y) : (E.lift R).map (E.lift S) f = E.functor.map f := by
  rw [CauchyLift.map_def]
  change E.functor.map R.isometry ≫ (E.sum R).map (E.sum S) preduals₂ (adj R.isometry ≫ f ≫ S.isometry) ≫
    adj (E.functor.map S.isometry) = _
  rw [E.map_sum, ← E.functor.map_dagger, ← E.functor.map_comp, ← E.functor.map_comp]
  simp only [Category.assoc, reassoc_of% R.hr, S.hr, Category.comp_id]

end WStar.Extension
