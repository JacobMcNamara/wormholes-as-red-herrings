module

public import Wormholes.SourceEnrichedClassifying
public import Wormholes.SourceEnrichedVertical

/-!
# Diagrams pointed at one vertex

An arrow to each vertex from one fixed vertex determines a diagram
on a codiscrete category, provided the arrows are invertible and the
distinguished arrow is the identity. The formulas below keep track
of the chosen representatives for the vertices.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Diagonal

open CategoryTheory Opposite Split
open scoped Simplicial

namespace Radial

variable {I C : Type*} [Category* C] {x y : C}

abbrev atVertex (s : Codiscrete I ⥤ C) (i : I) := s.obj ⟨i⟩

abbrev arrow (s : Codiscrete I ⥤ C) (i j : I) : atVertex s i ⟶ atVertex s j :=
  s.map (X := ⟨i⟩) (Y := ⟨j⟩) ()

/-- Read off the arrow between vertices, using the given endpoints. -/
def edge (s : Codiscrete I ⥤ C) (i j : I) (h : atVertex s i = x) (l : atVertex s j = y) :
    x ⟶ y := eqToHom h.symm ≫ arrow s i j ≫ eqToHom l

theorem edge_self (s : Codiscrete I ⥤ C) (i : I) (h : atVertex s i = x) :
    edge s i i h h = 𝟙 _ := by
  have : arrow s i i = 𝟙 _ := s.map_id _
  simp [edge,this]

theorem edge_comp {z : C} (s : Codiscrete I ⥤ C) (i j k : I)
    (h : atVertex s i = x) (l : atVertex s j = y) (m : atVertex s k = z) :
    edge s i j h l ≫ edge s j k l m = edge s i k h m := by
  subst x y z
  simp only [edge,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact (s.map_comp _ _).symm

theorem edge_congr {s t : Codiscrete I ⥤ C} {i j k l : I} (e : s = t) (ei : i = k)
    (ej : j = l) {h : atVertex s i = x} {d : atVertex s j = y}
    {h' : atVertex t k = x} {d' : atVertex t l = y} :
    edge s i j h d = edge t k l h' d' := by
  subst t k l
  rfl

variable [IsGroupoid C]

/-- Reconstruct the whole diagram from the arrows out of one vertex. -/
def diagram (p : I) (a : I → C) (r : ∀ i, a p ⟶ a i) : Codiscrete I ⥤ C where
  obj i := a i.as
  map {i j} _ := inv (r i.as) ≫ r j.as
  map_id _ := by simp
  map_comp _ _ := by simp

theorem diagram_edge (p : I) (a : I → C) (r : ∀ i, a p ⟶ a i) (hr : r p = 𝟙 _)
    (i : I) : edge (diagram p a r) p i rfl rfl = r i := by
  change 𝟙 _ ≫ (inv (r p) ≫ r i) ≫ 𝟙 _ = _
  simp [hr]

/-- To compare two diagrams it suffices to compare the vertices and all
the arrows from one fixed vertex. -/
theorem ext {s t : Codiscrete I ⥤ C} (p : I) (a : I → C)
    (hs : ∀ i, atVertex s i = a i) (ht : ∀ i, atVertex t i = a i)
    (h : ∀ i, edge s p i (hs p) (hs i) = edge t p i (ht p) (ht i)) : s = t := by
  have he (i j : I) : edge s i j (hs i) (hs j) = edge t i j (ht i) (ht j) := by
    apply (cancel_epi (edge s p i (hs p) (hs i))).mp
    rw [edge_comp,h,h,edge_comp]
  refine CategoryTheory.Functor.ext (fun i => (hs i.as).trans (ht i.as).symm) ?_
  rintro ⟨i⟩ ⟨j⟩ f
  have ha := congrArg (fun q => eqToHom (hs i) ≫ q ≫ eqToHom (hs j).symm) (he i j)
  simp only [edge,Category.assoc,eqToHom_trans_assoc,eqToHom_trans,
    eqToHom_refl,Category.id_comp,Category.comp_id] at ha
  exact ha

end Radial

open Radial

universe u v

variable {P Q : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}}
  {m n : ℕ} {x y : P.obj (op ⦋0⦌)}

local notation "c" P:arg n:arg => constant P (op ⦋n⦌)

abbrev Simplex (P : SimplexCategoryᵒᵖ ⥤ Cat.{v,u}) (n : ℕ) :=
  Codiscrete (Fin (n + 1)) ⥤ P.obj (op ⦋n⦌)

abbrev pull (a : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex P n) : Simplex P m :=
  (nerve P).map a.op s

abbrev push (η : P ⟶ Q) (s : Simplex P n) : Simplex Q n :=
  (map η).app (op ⦋n⦌) s

theorem vertex_pull (a : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex P n) (i : Fin (m + 1))
    (h : atVertex s (a.toOrderHom i) = (c P n).obj x) :
    atVertex (pull a s) i = (c P m).obj x :=
  (congrArg (P.map a.op).toFunctor.obj h).trans
    (Functor.congr_obj (constant_action P a.op) x).symm

theorem vertex_push (η : P ⟶ Q) (s : Simplex P n) (i : Fin (n + 1))
    (h : atVertex s i = (c P n).obj x) :
    atVertex (push η s) i = (c Q n).obj ((η.app (op ⦋0⦌)).toFunctor.obj x) :=
  (congrArg (η.app _).toFunctor.obj h).trans (Functor.congr_obj (constant_map η _) x).symm

set_option backward.isDefEq.respectTransparency false in
theorem edge_pull (a : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex P n) (i j : Fin (m + 1))
    (h : atVertex s (a.toOrderHom i) = (c P n).obj x)
    (l : atVertex s (a.toOrderHom j) = (c P n).obj y) :
    (vertical P x y).map a.op (edge s _ _ h l) =
      edge (pull a s) i j (vertex_pull a s i h) (vertex_pull a s j l) := by
  change along _ (constant_action P a.op) _ = _
  simp only [along,edge,Functor.map_comp,eqToHom_map,Category.assoc,
    eqToHom_trans_assoc,eqToHom_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem edge_push (η : P ⟶ Q) (s : Simplex P n) (i j : Fin (n + 1))
    (h : atVertex s i = (c P n).obj x) (l : atVertex s j = (c P n).obj y) :
    (mapVertical η x y).app _ (edge s i j h l) =
      edge (push η s) i j (vertex_push η s i h) (vertex_push η s j l) := by
  change along _ (constant_map η _) _ = _
  simp only [along,edge,Functor.map_comp,eqToHom_map,Category.assoc,
    eqToHom_trans_assoc,eqToHom_trans]
  rfl

end Wormholes.Source.Diagonal
