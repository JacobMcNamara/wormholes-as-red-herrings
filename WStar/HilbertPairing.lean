module

public import WStar.OppositeCategory
public import TauCeti.Analysis.InnerProductSpace.Category

/-!
# Contravariant and covariant Hilbert actions

Bundle a Hilbert-valued pairing with commuting actions into a functor
to the category of Hilbert-valued presheaves. The actions are taken as
bounded operators, so applications in concrete models need only verify
the usual operator identities.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert

universe v
variable (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

structure Pairing where
  obj : C → C → HilbertCat.{0,v} ℂ
  pre : ∀ {X X'} (Y : C), (X ⟶ X') → (obj X' Y →L[ℂ] obj X Y)
  post : ∀ {Y Y'} (X : C), (Y ⟶ Y') → (obj X Y →L[ℂ] obj X Y')
  pre_id : ∀ X Y, pre Y (𝟙 X) = ContinuousLinearMap.id ℂ _
  post_id : ∀ X Y, post X (𝟙 Y) = ContinuousLinearMap.id ℂ _
  pre_comp : ∀ {X X' V} (Y : C) (f : X ⟶ X') (g : X' ⟶ V),
    pre Y (f ≫ g) = (pre Y f).comp (pre Y g)
  post_comp : ∀ {Y Y' V} (X : C) (f : Y ⟶ Y') (g : Y' ⟶ V),
    post X (f ≫ g) = (post X g).comp (post X f)
  pre_add : ∀ {X X'} (Y : C) (f g : X ⟶ X'), pre Y (f + g) = pre Y f + pre Y g
  post_add : ∀ {Y Y'} (X : C) (f g : Y ⟶ Y'), post X (f + g) = post X f + post X g
  pre_smul : ∀ {X X'} (Y : C) (c : ℂ) (f : X ⟶ X'), pre Y (c • f) = c • pre Y f
  post_smul : ∀ {Y Y'} (X : C) (c : ℂ) (g : Y ⟶ Y'), post X (c • g) = c • post X g
  pre_dagger : ∀ {X X'} (Y : C) (f : X ⟶ X'), pre Y (dagger f) = (pre Y f).adjoint
  post_dagger : ∀ {Y Y'} (X : C) (g : Y ⟶ Y'), post X (dagger g) = (post X g).adjoint
  commute : ∀ {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
    (post X g).comp (pre Y f) = (pre Y' f).comp (post X' g)

namespace Pairing

variable {C} (P : Pairing.{v} C) {X Y Y' : C}

def against (Y : C) : Cᵒᵖ ⥤ HilbertCat.{0,v} ℂ where
  obj X := P.obj X.unop Y
  map f := P.pre Y f.unop
  map_id X := P.pre_id X.unop Y
  map_comp f g := P.pre_comp Y g.unop f.unop

instance (Y : C) : (P.against Y).Additive where
  map_add := by intro A B f g; exact P.pre_add Y f.unop g.unop

instance (Y : C) : Functor.Linear ℂ (P.against Y) where
  map_smul := by intro A B f c; exact P.pre_smul Y c f.unop

instance (Y : C) : (P.against Y).PreservesDagger where
  map_dagger f := P.pre_dagger Y f.unop

def test (X : C) : C ⥤ HilbertCat.{0,v} ℂ where
  obj Y := P.obj X Y
  map g := P.post X g
  map_id Y := P.post_id X Y
  map_comp f g := P.post_comp X f g

instance (X : C) : (P.test X).Additive where
  map_add := by intro Y Z f g; exact P.post_add X f g

instance (X : C) : Functor.Linear ℂ (P.test X) where
  map_smul := by intro Y Z f c; exact P.post_smul X c f

instance (X : C) : (P.test X).PreservesDagger where
  map_dagger g := P.post_dagger X g

def transform (g : Y ⟶ Y') : P.against Y ⟶ P.against Y' where
  app X := P.post X.unop g
  naturality _ _ f := P.commute f.unop g

def yoneda : C ⥤ (Cᵒᵖ ⥤ HilbertCat.{0,v} ℂ) where
  obj Y := P.against Y
  map g := P.transform g
  map_id Y := NatTrans.ext (funext fun X => P.post_id X.unop Y)
  map_comp f g := NatTrans.ext (funext fun X => P.post_comp X.unop f g)

theorem transform_dagger (g : Y ⟶ Y') :
    P.transform (dagger g) = (P.transform g).dagger := by
  apply NatTrans.ext
  funext X
  rw [NatTrans.dagger_app]
  exact P.post_dagger X.unop g

def component (τ : P.against Y ⟶ P.against Y') (X : C) : P.obj X Y →L[ℂ] P.obj X Y' :=
  τ.app (Opposite.op X)

theorem component_natural (τ : P.against Y ⟶ P.against Y') {X X' : C}
    (f : X ⟶ X') (z : P.obj X' Y) :
    P.component τ X (P.pre Y f z) = P.pre Y' f (P.component τ X' z) := by
  have h : (P.component τ X).comp (P.pre Y f) =
      (P.pre Y' f).comp (P.component τ X') := τ.naturality f.op
  exact DFunLike.congr_fun h z

theorem component_transform (g : Y ⟶ Y') (X : C) :
    P.component (P.transform g) X = P.post X g := rfl

theorem component_ext {τ σ : P.against Y ⟶ P.against Y'}
    (h : ∀ X, P.component τ X = P.component σ X) : τ = σ :=
  NatTrans.ext (funext fun X => h X.unop)

end Pairing
end WStar.Hilbert
