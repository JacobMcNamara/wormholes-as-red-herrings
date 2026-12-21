module

public import Wormholes.SpatialComponentIsoGroupoid
public import Wormholes.SpatialTwist

/-!
# Applying a functor to each connected component

A functor C ⥤ D acts on the objects Aᵢ and their isomorphisms.
It preserves the index set and the bijection of components.
This construction gives conjugation and duality on finite
disjoint unions from those on connected spatial manifolds.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v u' v' u'' v''

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E] (F : C ⥤ D)

/-- Apply F to each component and keep the index set fixed. -/
def mapObj (A : Boundary.{w} C) : Boundary.{w} D :=
  ⟨A.Index, F.obj ∘ A.piece⟩

variable {A B A' B' : Boundary.{w} C}

def mapComponentwiseIso (f : ComponentwiseIso A B) : ComponentwiseIso (mapObj F A) (mapObj F B) :=
  ⟨f.indexEquiv, fun i => F.mapIso (f.onPiece i)⟩

theorem ComponentwiseIso.ext_onPiece {e : A.Index ≃ B.Index}
    {f g : ∀ i, A.piece i ≅ B.piece (e i)} (h : ∀ i, f i = g i) :
    (⟨e, f⟩ : ComponentwiseIso A B) = ⟨e, g⟩ := by rw [funext h]

theorem mapComponentwiseIso_ident (A : Boundary.{w} C) :
    mapComponentwiseIso F (ident A) = ident (mapObj F A) :=
  ComponentwiseIso.ext_onPiece fun i => F.mapIso_refl (A.piece i)

theorem mapComponentwiseIso_comp (g : ComponentwiseIso B A') (f : ComponentwiseIso A B) :
    mapComponentwiseIso F (comp g f) = comp (mapComponentwiseIso F g) (mapComponentwiseIso F f) :=
  ComponentwiseIso.ext_onPiece fun i => F.mapIso_trans (f.onPiece i) (g.onPiece (f.indexEquiv i))

def map : Boundary.{w} C ⥤ Boundary.{w} D where
  obj := mapObj F
  map f := mapComponentwiseIso F f
  map_id := mapComponentwiseIso_ident F
  map_comp f g := mapComponentwiseIso_comp F g f

theorem map_obj_index (A : Boundary.{w} C) : ((map F).obj A).Index = A.Index := rfl

theorem map_obj_piece (A : Boundary.{w} C) (i : A.Index) :
    ((map F).obj A).piece i = F.obj (A.piece i) := rfl

theorem map_indexEquiv (f : ComponentwiseIso A B) :
    (show ComponentwiseIso ((map F).obj A) ((map F).obj B) from (map F).map f).indexEquiv = f.indexEquiv := rfl

theorem map_onPiece (f : ComponentwiseIso A B) (i : A.Index) :
    (show ComponentwiseIso ((map F).obj A) ((map F).obj B) from (map F).map f).onPiece i =
      F.mapIso (f.onPiece i) := rfl

theorem map_id (C : Type u) [Category.{v} C] :
    map.{w} (𝟭 C) = 𝟭 (Boundary.{w} C) := rfl

theorem map_comp (secondFunctor : D ⥤ E) : map.{w} (F ⋙ secondFunctor) = map F ⋙ map secondFunctor := rfl

theorem map_involutive (J : C ⥤ C) (h : J ⋙ J = 𝟭 C) :
    map.{w} J ⋙ map J = 𝟭 (Boundary.{w} C) := by
  rw [← map_comp, h, map_id]

theorem map_involutive_obj (J : C ⥤ C) (h : J ⋙ J = 𝟭 C) (A : Boundary.{w} C) :
    (map J).obj ((map J).obj A) = A :=
  Functor.congr_obj (map_involutive J h) A

theorem map_involutive_arrow (J : C ⥤ C) (h : J ⋙ J = 𝟭 C) (f : ComponentwiseIso A B) :
    (map J).map ((map J).map f) =
      eqToHom (map_involutive_obj J h A) ≫ f ≫ eqToHom (map_involutive_obj J h B).symm :=
  Functor.congr_hom (map_involutive J h) f

theorem map_commute (J K : C ⥤ C) (h : J ⋙ K = K ⋙ J) :
    map.{w} J ⋙ map K = map K ⋙ map J := by
  rw [← map_comp, ← map_comp, h]

omit [Category D] in
private theorem same_index {I : Type w} [Finite I] {f g : I → D} (h : ∀ i, f i = g i) :
    (⟨I, f⟩ : Boundary.{w} D) = ⟨I, g⟩ := by rw [funext h]

theorem map_empty : (map.{w} F).obj (empty C) = empty D :=
  same_index (fun i => PEmpty.elim i)

theorem map_sum (A B : Boundary.{w} C) :
    (map F).obj (A.sum B) = ((map F).obj A).sum ((map F).obj B) := by
  apply same_index
  rintro (i | i) <;> rfl

private theorem relabel_square (hA : A = A') (hB : B = B')
    (f : ComponentwiseIso A B) (g : ComponentwiseIso A' B') (he : HEq f.indexEquiv g.indexEquiv)
    (hp : ∀ i j, HEq i j → HEq (f.onPiece i) (g.onPiece j)) :
    f ≫ eqToHom hB = eqToHom hA ≫ g := by
  subst A' B'
  have hfg : f = g := by
    obtain ⟨e, f⟩ := f
    obtain ⟨e', g⟩ := g
    have ee : e = e' := eq_of_heq he
    subst e'
    exact ComponentwiseIso.ext_onPiece fun i => eq_of_heq (hp i i (HEq.refl i))
  rw [hfg]
  simp

theorem map_pair (f : ComponentwiseIso A B) (g : ComponentwiseIso A' B') :
    (map F).map (pair f g) ≫ eqToHom (map_sum F B B') =
      eqToHom (map_sum F A A') ≫ pair (mapComponentwiseIso F f) (mapComponentwiseIso F g) := by
  refine relabel_square (map_sum F A A') (map_sum F B B') _ _ HEq.rfl ?_
  intro i j hij
  have h : i = j := eq_of_heq hij
  subst j
  rcases i with (i | i) <;> rfl

theorem map_twist (θ : 𝟭 C ≅ 𝟭 C) (η : 𝟭 D ≅ 𝟭 D)
    (h : ∀ X : C, F.mapIso (θ.app X) = η.app (F.obj X)) (A : Boundary.{w} C) :
    (map F).map (twist θ A) = twist η ((map F).obj A) :=
  ComponentwiseIso.ext_onPiece fun i => h (A.piece i)

end Wormholes.Spatial.Boundary
