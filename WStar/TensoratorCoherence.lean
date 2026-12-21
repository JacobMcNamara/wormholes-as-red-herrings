module

public import WStar.Tensorator
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Monoidal coherence tested on the generators

The unit and associativity equations and compatibility with exchange
are equalities of natural transformations between separately normal
functors. Thus their generator components suffice.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace WStar.Tensorator

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [DaggerCategory D]
  {H : C ⥤ D} (m : Tensorator H)

def Assoc (X Y Z : C) : Prop :=
  (m.app X Y).hom ▷ H.obj Z ≫ (m.app (X ⊗ Y) Z).hom ≫ H.map (α_ X Y Z).hom =
    (α_ (H.obj X) (H.obj Y) (H.obj Z)).hom ≫ H.obj X ◁ (m.app Y Z).hom ≫
      (m.app X (Y ⊗ Z)).hom

def UnitLeft (e : 𝟙_ D ≅ H.obj (𝟙_ C)) (X : C) : Prop :=
  (λ_ (H.obj X)).inv ≫ e.hom ▷ H.obj X ≫ (m.app (𝟙_ C) X).hom = H.map (λ_ X).inv

def UnitRight (e : 𝟙_ D ≅ H.obj (𝟙_ C)) (X : C) : Prop :=
  (ρ_ (H.obj X)).inv ≫ H.obj X ◁ e.hom ≫ (m.app X (𝟙_ C)).hom = H.map (ρ_ X).inv

def Swap [BraidedCategory C] [BraidedCategory D] (X Y : C) : Prop :=
  (β_ (H.obj X) (H.obj Y)).hom ≫ (m.app Y X).hom =
    (m.app X Y).hom ≫ H.map (β_ X Y).hom

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)]
  [H.Additive] [H.PreservesDagger] {I : A ⥤ C}
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  (g : Generates.{w} I) (h : preduals₁.Normal preduals₂ H) (e : 𝟙_ D ≅ H.obj (𝟙_ C))

include g h

theorem unitLeft_of_generators (l : ∀ A, m.UnitLeft e (I.obj A)) (X : C) :
    m.UnitLeft e X := by
  apply g.image_ext h X
  intro A f
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, m.natural_right,
    ← Category.assoc _ (m.app (𝟙_ C) _).hom, ← Category.assoc _ _ (H.map (𝟙_ C ◁ f)),
    show _ = _ from l A, ← H.map_comp, ← H.map_comp, leftUnitor_inv_naturality]

theorem unitRight_of_generators (r : ∀ A, m.UnitRight e (I.obj A)) (X : C) :
    m.UnitRight e X := by
  apply g.image_ext h X
  intro A f
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, m.natural_left,
    ← Category.assoc _ (m.app _ (𝟙_ C)).hom, ← Category.assoc _ _ (H.map (f ▷ 𝟙_ C)),
    show _ = _ from r A, ← H.map_comp, ← H.map_comp, rightUnitor_inv_naturality]

variable [MonoidalPreadditive D] (t : preduals₂.TensorAction)
include t

theorem assoc_of_generators (a : ∀ X Y Z, m.Assoc (I.obj X) (I.obj Y) (I.obj Z))
    (X Y Z : C) : m.Assoc X Y Z := by
  apply g.triple_ext h t X Y Z
  intro U V W f r s
  rw [tensorHom_comp_whiskerRight_assoc, m.natural,
    ← whiskerRight_comp_tensorHom_assoc, reassoc_of% m.natural (f ⊗ₘ r) s,
    ← H.map_comp, associator_naturality, H.map_comp, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc, m.natural,
    ← whiskerLeft_comp_tensorHom_assoc, m.natural]
  simp only [← Category.assoc]
  exact congrArg (· ≫ H.map (f ⊗ₘ (r ⊗ₘ s))) (by simpa only [Assoc, ← Category.assoc] using a U V W)

theorem swap_of_generators [BraidedCategory C] [BraidedCategory D]
    (b : ∀ X Y, m.Swap (I.obj X) (I.obj Y)) (X Y : C) : m.Swap X Y := by
  apply g.tensor_ext h t X Y
  intro U V f r
  rw [BraidedCategory.braiding_naturality_assoc, m.natural, reassoc_of% m.natural f r,
    ← H.map_comp, BraidedCategory.braiding_naturality, H.map_comp,
    ← Category.assoc, show _ = _ from b U V, Category.assoc]

/-- The Mathlib structure from three families of generator identities. -/
def monoidalOfGenerators (l : ∀ X, m.UnitLeft e (I.obj X)) (r : ∀ X, m.UnitRight e (I.obj X))
    (a : ∀ X Y Z, m.Assoc (I.obj X) (I.obj Y) (I.obj Z)) : H.CoreMonoidal where
  εIso := e
  μIso := m.app
  μIso_hom_natural_left := m.natural_left
  μIso_hom_natural_right X f := m.natural_right X f
  associativity := m.assoc_of_generators g h t a
  left_unitality X := by
    apply (cancel_epi (λ_ (H.obj X)).inv).mp
    rw [Iso.inv_hom_id, ← Category.assoc _ _ (H.map _), ← Category.assoc,
      show _ = _ from m.unitLeft_of_generators g h e l X, ← H.map_comp, Iso.inv_hom_id, H.map_id]
  right_unitality X := by
    apply (cancel_epi (ρ_ (H.obj X)).inv).mp
    rw [Iso.inv_hom_id, ← Category.assoc _ _ (H.map _), ← Category.assoc,
      show _ = _ from m.unitRight_of_generators g h e r X, ← H.map_comp, Iso.inv_hom_id, H.map_id]

end WStar.Tensorator
