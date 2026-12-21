module

public import WStar.NormalSum

/-!
# Generation under orthogonal sums and dagger retracts

A resolution exhibits an object as a summand of a sum of images.
Natural transformations out of a normal dagger functor are determined
on the generators of such resolutions.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace WStar

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [DaggerCategory C] (I : A ⥤ C)

/-- A realization of an object as the range of a projection on an
orthogonal sum of objects in the image of a functor. -/
structure Resolution (X : C) where
  Index : Type w
  label : Index → A
  sum : C
  inclusion : ∀ i, I.obj (label i) ⟶ sum
  hu : IsOrthogonalSum inclusion
  isometry : X ⟶ sum
  hr : isometry ≫ dagger isometry = 𝟙 X

/-- Every object is a summand of an orthogonal sum of images. -/
def Generates : Prop := ∀ X : C, Nonempty (Resolution.{w} I X)

/-- The tautological resolution at a generator. -/
def Resolution.single (X : A) : Resolution.{w} I (I.obj X) where
  Index := PUnit
  label _ := X
  sum := I.obj X
  inclusion _ := 𝟙 _
  hu := {
    isometry := by intro i; simp
    orthogonal := fun h => (h (Subsingleton.elim _ _)).elim
    hom_ext := by intro _ _ _ h; simpa using h PUnit.unit }
  isometry := 𝟙 _
  hr := by simp

variable {I} [Linear ℂ C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D] [∀ X Y : D, Norm (X ⟶ Y)]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  {H : C ⥤ D} [H.Additive] [H.PreservesDagger] (hH : preduals₁.Normal preduals₂ H)

include hH in
theorem Resolution.hom_ext {X : C} (R : Resolution.{w} I X) {Y : D} {f g : H.obj X ⟶ Y}
    (h : ∀ i, H.map (R.inclusion i ≫ dagger R.isometry) ≫ f = H.map (R.inclusion i ≫ dagger R.isometry) ≫ g) :
    f = g := by
  have e : H.map (dagger R.isometry) ≫ f = H.map (dagger R.isometry) ≫ g := by
    apply (R.hu.map hH).hom_ext
    simpa only [H.map_comp, Category.assoc] using h
  have t := congrArg (H.map R.isometry ≫ ·) e
  rwa [← Category.assoc, ← Category.assoc, ← H.map_comp, R.hr, H.map_id,
    Category.id_comp, Category.id_comp] at t

include hH in
theorem Generates.nat_ext (hI : Generates.{w} I) {targetFunctor : C ⥤ D} {a b : H ⟶ targetFunctor}
    (h : ∀ X, a.app (I.obj X) = b.app (I.obj X)) : a = b := by
  apply NatTrans.ext
  funext X
  obtain ⟨R⟩ := hI X
  apply R.hom_ext hH
  intro i
  rw [a.naturality, b.naturality, h]

end WStar
