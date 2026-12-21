module

public import TauCeti.Analysis.InnerProductSpace.Category
public import TauCeti.CategoryTheory.Dagger.Functor
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import SuperHilbert.IntertwinerEmbedding

/-!
# Strongly continuous unitary representations

The objects are unitary actions continuous on each vector. All bounded
intertwiners are allowed, with their operator norm and Hilbert adjoint.
A natural family of such actions lifts a Hilbert space valued functor
to this category, preserving any additive, linear and dagger structure.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace SuperHilbert

universe h

structure UnitaryRep (G : Type*) [Group G] [TopologicalSpace G] where
  space : HilbertCat.{0,h} ℂ
  ρ : G →* (space ≃ₗᵢ[ℂ] space)
  continuous : ∀ x, Continuous (fun g => ρ g x)

namespace UnitaryRep

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The space of bounded linear intertwiners. -/
def intertwiners (X Y : UnitaryRep.{h} G) : Submodule ℂ (X.space →L[ℂ] Y.space) where
  carrier := {T | ∀ g x, T (X.ρ g x) = Y.ρ g (T x)}
  zero_mem' g x := (map_zero (Y.ρ g)).symm
  add_mem' {T U} hT hU g x := by
    change T (X.ρ g x) + U (X.ρ g x) = Y.ρ g (T x + U x)
    rw [hT, hU, map_add]
  smul_mem' c T hT g x := by
    change c • T (X.ρ g x) = Y.ρ g (c • T x)
    rw [hT, map_smul]

theorem isClosed_intertwiners (X Y : UnitaryRep.{h} G) :
    IsClosed (intertwiners X Y : Set (X.space →L[ℂ] Y.space)) := by
  change IsClosed {T : X.space →L[ℂ] Y.space | ∀ g x, T (X.ρ g x) = Y.ρ g (T x)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun x =>
    isClosed_eq (continuous_id.clm_apply continuous_const)
      ((Y.ρ g).continuous.comp (continuous_id.clm_apply continuous_const))

instance : Category (UnitaryRep.{h} G) where
  Hom X Y := ↥(intertwiners X Y)
  id X := ⟨ContinuousLinearMap.id ℂ X.space, fun _ _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun k x =>
    (congrArg g.val (f.property k x)).trans (g.property k _)⟩
  id_comp f := Subtype.ext (ContinuousLinearMap.comp_id f.val)
  comp_id f := Subtype.ext (ContinuousLinearMap.id_comp f.val)
  assoc f g k := Subtype.ext (ContinuousLinearMap.comp_assoc k.val g.val f.val).symm

variable {X Y Z : UnitaryRep.{h} G}

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.val = g.val) : f = g := Subtype.ext h

@[simp] theorem id_val (X : UnitaryRep.{h} G) :
    (𝟙 X : intertwiners X X).val = ContinuousLinearMap.id ℂ X.space := rfl

@[simp] theorem comp_val (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = g.val.comp f.val := rfl

theorem intertwines (f : X ⟶ Y) (k : G) (x : X.space) :
    f.val (X.ρ k x) = Y.ρ k (f.val x) :=
  f.property k x

instance : Preadditive (UnitaryRep.{h} G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (intertwiners X Y))
  add_comp _ _ _ f g k := Subtype.ext (ContinuousLinearMap.comp_add k.val f.val g.val)
  comp_add _ _ _ f g k := Subtype.ext (ContinuousLinearMap.add_comp g.val k.val f.val)

instance : Linear ℂ (UnitaryRep.{h} G) where
  homModule X Y := inferInstanceAs (Module ℂ (intertwiners X Y))
  smul_comp _ _ _ c f g := Subtype.ext (ContinuousLinearMap.comp_smul g.val c f.val)
  comp_smul _ _ _ f c g := Subtype.ext (ContinuousLinearMap.smul_comp c g.val f.val)

instance (X Y : UnitaryRep.{h} G) : Norm (X ⟶ Y) := ⟨fun f => ‖f.val‖⟩

@[simp] theorem zero_val (X Y : UnitaryRep.{h} G) : (0 : X ⟶ Y).val = 0 := rfl

@[simp] theorem add_val (f g : X ⟶ Y) : (f + g).val = f.val + g.val := rfl

@[simp] theorem smul_val (c : ℂ) (f : X ⟶ Y) : (c • f).val = c • f.val := rfl

@[simp] theorem norm_val (f : X ⟶ Y) : ‖f.val‖ = ‖f‖ := rfl

instance : DaggerCategory (UnitaryRep.{h} G) where
  dagger f := ⟨f.val.adjoint, adjoint_intertwines f.val f.property⟩
  dagger_id _ := Subtype.ext ContinuousLinearMap.adjoint_id
  dagger_comp f g := Subtype.ext (ContinuousLinearMap.adjoint_comp g.val f.val)
  dagger_dagger f := Subtype.ext (ContinuousLinearMap.adjoint_adjoint f.val)

@[simp] theorem dagger_val (f : X ⟶ Y) : (dagger f).val = f.val.adjoint := rfl

instance : DaggerPreadditive (UnitaryRep.{h} G) where
  dagger_add f g := Subtype.ext (map_add ContinuousLinearMap.adjoint f.val g.val)

instance : DaggerLinear ℂ (UnitaryRep.{h} G) where
  dagger_smul c f := Subtype.ext (map_smulₛₗ ContinuousLinearMap.adjoint c f.val)

variable (G)

/-- The faithful linear dagger functor forgetting the action. -/
def forget : UnitaryRep.{h} G ⥤ HilbertCat.{0,h} ℂ where
  obj X := X.space
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget.{h} G).Faithful where
  map_injective h := Subtype.ext h

instance : (forget.{h} G).Additive where
  map_add := rfl

instance : (forget.{h} G).Linear ℂ where
  map_smul := by intros; rfl

instance : (forget.{h} G).PreservesDagger where
  map_dagger _ := rfl

variable {G} {C : Type*} [Category* C] (F : C ⥤ HilbertCat.{0,h} ℂ)
  (ρ : ∀ X : C, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
  (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))
  (cont : ∀ X x, Continuous (fun g => ρ X g x))

/-- Regard a functor together with a natural action as a functor to representations. -/
def induced : C ⥤ UnitaryRep.{h} G where
  obj X := ⟨F.obj X, ρ X, cont X⟩
  map f := ⟨F.map f, nat f⟩
  map_id X := Subtype.ext (F.map_id X)
  map_comp f g := Subtype.ext (F.map_comp f g)

theorem induced_forget : induced F ρ nat cont ⋙ forget G = F := rfl

instance [F.Faithful] : (induced F ρ nat cont).Faithful where
  map_injective h := F.map_injective (congrArg Subtype.val h)

instance [Preadditive C] [F.Additive] : (induced F ρ nat cont).Additive where
  map_add := Subtype.ext F.map_add

instance [Preadditive C] [Linear ℂ C] [F.Additive] [F.Linear ℂ] :
    (induced F ρ nat cont).Linear ℂ where
  map_smul f c := Subtype.ext (F.map_smul c f)

instance [DaggerCategory C] [F.PreservesDagger] : (induced F ρ nat cont).PreservesDagger where
  map_dagger f := Subtype.ext (F.map_dagger f)

end UnitaryRep
end SuperHilbert
