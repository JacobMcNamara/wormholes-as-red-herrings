module

public import WStar.Completion
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.Dagger.Functor

/-!
# Transport of W*-Cauchy completeness

A dagger equivalence with unitary counit carries orthogonal sums and
projection splittings to the target. The proof uses only the additive
dagger structures and the equivalence.
-/

@[expose] public section

open CategoryTheory TauCeti

namespace WStar

universe w

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [DaggerCategory C] [DaggerCategory D]

theorem IsCauchyComplete.of_unitary_equivalence (c : IsCauchyComplete.{w} C) (e : C ≌ D)
    [e.functor.Additive] [e.functor.PreservesDagger] [e.inverse.PreservesDagger]
    (he : ∀ X, e.counitIso.inv.app X = dagger (e.counitIso.hom.app X)) :
    IsCauchyComplete.{w} D where
  sums ι X := by
    obtain ⟨S, u, hu⟩ := c.sums ι (fun i => e.inverse.obj (X i))
    refine ⟨e.functor.obj S, fun i => e.counitIso.inv.app (X i) ≫ e.functor.map (u i), ?_⟩
    have hi (Y) : dagger (e.counitIso.inv.app Y) = e.counitIso.hom.app Y := by
      rw [he, dagger_dagger]
    constructor
    · intro i
      rw [dagger_comp, hi, Category.assoc, ← Category.assoc (e.functor.map (u i)),
        ← e.functor.map_dagger, ← e.functor.map_comp, hu.isometry, e.functor.map_id,
        Category.id_comp, e.counitIso.inv_hom_id_app]
      rfl
    · intro i j hij
      rw [dagger_comp, Category.assoc, ← Category.assoc (e.functor.map (u i)),
        ← e.functor.map_dagger, ← e.functor.map_comp, hu.orthogonal hij, e.functor.map_zero,
        Limits.zero_comp, Limits.comp_zero]
    · intro Z f g h
      apply (cancel_mono (e.counitIso.inv.app Z)).mp
      obtain ⟨a, ha⟩ := e.functor.map_surjective (f ≫ e.counitIso.inv.app Z)
      obtain ⟨b, hb⟩ := e.functor.map_surjective (g ≫ e.counitIso.inv.app Z)
      rw [← ha, ← hb]
      apply congrArg e.functor.map
      apply hu.hom_ext
      intro i
      apply e.functor.map_injective
      rw [e.functor.map_comp, e.functor.map_comp, ha, hb]
      apply (cancel_epi (e.counitIso.inv.app (X i))).mp
      simpa only [Category.assoc] using
        congrArg (fun t => t ≫ e.counitIso.inv.app Z) (h i)
  splits {X} p hi hs := by
    obtain ⟨Y, i, hy, hp⟩ := c.splits (e.inverse.map p)
      (by rw [← e.inverse.map_comp, hi]) (by rw [← e.inverse.map_dagger, hs])
    refine ⟨e.functor.obj Y, e.functor.map i ≫ e.counitIso.hom.app X, ?_, ?_⟩
    · rw [dagger_comp, ← he, Category.assoc, ← Category.assoc (e.counitIso.hom.app X),
        e.counitIso.hom_inv_id_app, Category.id_comp, ← e.functor.map_dagger,
        ← e.functor.map_comp, hy, e.functor.map_id]
    · rw [dagger_comp, ← he, Category.assoc, ← Category.assoc (dagger (e.functor.map i)),
        ← e.functor.map_dagger, ← e.functor.map_comp, hp]
      change e.counitIso.inv.app X ≫ (e.inverse ⋙ e.functor).map p ≫ e.counitIso.hom.app X = _
      rw [e.counitIso.hom.naturality, ← Category.assoc, e.counitIso.inv_hom_id_app,
        Category.id_comp, Functor.id_map]

end WStar
