module

public import Wormholes.SpatialBoundaryPointwise

/-!
# Hermitian structures on disjoint unions

A componentwise natural isomorphism is natural under arbitrary
permutations and changes of the individual pieces. Its inverse-dual
comparison uses the two given double identifications and the original
twist, each applied on the same components.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component]
  (B T : Component ⥤ Component) (θ : 𝟭 Component ≅ 𝟭 Component) (ρ : 𝟭 Component ≅ B ⋙ T)

def rhoFamily (A : Boundary.{w} Component) : A ⟶ (map T).obj ((map B).obj A) :=
  pointwise A.piece (fun i => T.obj (B.obj (A.piece i))) (fun i => ρ.hom.app (A.piece i))

theorem rhoFamily_natural {A A' : Boundary.{w} Component} (f : A ⟶ A') :
    f ≫ rhoFamily B T ρ A' = rhoFamily B T ρ A ≫ (map T).map ((map B).map f) := by
  refine ComponentwiseIso.ext_onPiece (A := A) (B := (map T).obj ((map B).obj A'))
    (e := (show ComponentwiseIso A A' from f).indexEquiv) ?_
  intro i
  exact Iso.ext (ρ.hom.naturality ((show ComponentwiseIso A A' from f).onPiece i).hom)

variable (hb : B ⋙ B = 𝟭 Component) (ht : T ⋙ T = 𝟭 Component)

theorem rhoFamily_dual
    (h : ∀ X, ρ.hom.app X ≫ T.map (ρ.hom.app (B.obj X)) =
      θ.hom.app X ≫ eqToHom (Functor.congr_obj hb X).symm ≫
        eqToHom (Functor.congr_obj ht (B.obj (B.obj X))).symm)
    (A : Boundary.{w} Component) :
    rhoFamily B T ρ A ≫ (map T).map (rhoFamily B T ρ ((map B).obj A)) =
      twist θ A ≫ eqToHom (Functor.congr_obj (map_involutive B hb) A).symm ≫
        eqToHom (Functor.congr_obj (map_involutive T ht) ((map B).obj ((map B).obj A))).symm := by
  let X := A.piece
  let Y := fun i => T.obj (B.obj (X i))
  let Z := fun i => B.obj (B.obj (X i))
  let R := fun i => T.obj (T.obj (Z i))
  let r := fun i => ρ.hom.app (X i)
  let k := fun i => T.map (ρ.hom.app (B.obj (X i)))
  let g := fun i => eqToHom (Functor.congr_obj hb (X i)).symm
  let l := fun i => eqToHom (Functor.congr_obj ht (Z i)).symm
  let t := fun i => θ.hom.app (X i)
  have hk : (map T).map (rhoFamily B T ρ ((map B).obj A)) = pointwise Y R k :=
    map_pointwise T (fun i => B.obj (X i)) (fun i => T.obj (Z i))
      (fun i => ρ.hom.app (B.obj (X i)))
  have hg : (show family X ⟶ family Z from pointwise X Z g) =
      eqToHom (Functor.congr_obj (map_involutive B hb) A).symm :=
    pointwise_eqToHom X Z (fun i => (Functor.congr_obj hb (X i)).symm)
  have hl : (show family Z ⟶ family R from pointwise Z R l) =
      eqToHom (Functor.congr_obj (map_involutive T ht) ((map B).obj ((map B).obj A))).symm :=
    pointwise_eqToHom Z R (fun i => (Functor.congr_obj ht (Z i)).symm)
  have ht' : (show family X ⟶ family X from pointwise X X t) = twist θ A :=
    pointwise_twist X θ
  rw [hk, ← hg, ← hl, ← ht']
  refine (pointwise_trans X Y R r k).trans ?_
  refine ((pointwise_eq_iff X R _ (fun i => t i ≫ g i ≫ l i)).mpr (fun i => h (X i))).trans ?_
  exact ((congrArg (fun m : family X ⟶ family R =>
    (show family X ⟶ family X from pointwise X X t) ≫ m) (pointwise_trans X Z R g l)).trans
      (pointwise_trans X X R t (fun i => g i ≫ l i))).symm

end Wormholes.Spatial.Boundary
