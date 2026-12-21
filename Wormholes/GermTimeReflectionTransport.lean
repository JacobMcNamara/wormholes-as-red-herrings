module

public import Wormholes.GermTimeReflection

/-! # Transport of time reflections along cooriented ambient germs -/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TimeReflection

open CategoryTheory
open scoped Manifold ContDiff

universe u

variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace]
    {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace} {A B C : CoorientedSlice.{u} smoothModel}

@[ext] theorem ext {r s : TimeReflection A} (h : r.change = s.change) : r = s := by
  cases r
  cases s
  cases h
  rfl

/-- Conjugate the reflection by the germ of diffeomorphism e preserving the arrow of time. -/
def transport (r : TimeReflection A) (e : A ≅ B) : TimeReflection B where
  change := e.inv ≫ r.change ≫ (CoorientedSlice.dual smoothModel).map e.hom
  fixed := by
    let f : Arrow A.slice B.slice := e.hom.val
    let g : Arrow B.slice A.slice := e.inv.val
    let t : Arrow A.slice A.slice := r.change.val
    have ht : t.onSlice = Homeomorph.refl A.slice := r.fixed
    change (g.trans (t.trans f)).onSlice = Homeomorph.refl B.slice
    rw [Arrow.onSlice_trans, Arrow.onSlice_trans, ht]
    change g.onSlice.trans f.onSlice = Homeomorph.refl B.slice
    have he : g.trans f = Arrow.refl B.slice :=
      congrArg (fun k : B ⟶ B => k.val) e.inv_hom_id
    exact (Arrow.onSlice_trans _ _).symm.trans ((congrArg Arrow.onSlice he).trans (Arrow.onSlice_refl _))
  twice := by
    let f : Arrow A.slice B.slice := e.hom.val
    let g : Arrow B.slice A.slice := e.inv.val
    let t : Arrow A.slice A.slice := r.change.val
    have hfg : f.trans g = Arrow.refl A.slice :=
      congrArg (fun k : A ⟶ A => k.val) e.hom_inv_id
    have hgf : g.trans f = Arrow.refl B.slice :=
      congrArg (fun k : B ⟶ B => k.val) e.inv_hom_id
    have ht : t.trans t = Arrow.refl A.slice :=
      congrArg (fun k : A ⟶ A => k.val) r.twice
    apply Subtype.ext
    change (g.trans (t.trans f)).trans (g.trans (t.trans f)) = Arrow.refl B.slice
    calc
      _ = g.trans (t.trans ((f.trans g).trans (t.trans f))) := by
        simp only [Arrow.assoc]
      _ = g.trans ((t.trans t).trans f) := by rw [hfg, Arrow.refl_trans, Arrow.assoc]
      _ = Arrow.refl B.slice := by rw [ht, Arrow.refl_trans, hgf]

@[simp] theorem transport_change (r : TimeReflection A) (e : A ≅ B) :
    (r.transport e).change = e.inv ≫ r.change ≫ (CoorientedSlice.dual smoothModel).map e.hom := rfl

@[simp] theorem transport_refl (r : TimeReflection A) : r.transport (Iso.refl A) = r := by
  apply ext
  simp [transport]

theorem transport_trans (r : TimeReflection A) (e : A ≅ B) (f : B ≅ C) :
    (r.transport e).transport f = r.transport (e.trans f) := by
  apply ext
  simp [transport, Functor.map_comp, Category.assoc]

@[simp] theorem transport_symm (r : TimeReflection A) (e : A ≅ B) :
    (r.transport e).transport e.symm = r := by
  rw [transport_trans]
  simp

end Wormholes.Spatial.Germ.TimeReflection
