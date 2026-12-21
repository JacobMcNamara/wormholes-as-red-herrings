module

public import Wormholes.SpatialGluingAlongUnion
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# An equivalence preserves disjoint union

Transport the coproduct of the two regions and its two inclusions
along an equivalence of categories.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.UnionCone

open CategoryTheory

universe e h

variable {E : Type e} [Category.{h} E] {M N : E}

/-- An equivalence takes coproducts to coproducts. -/
def transfer (K : E ≌ E) (p : UnionCone M N) :
    UnionCone (K.functor.obj M) (K.functor.obj N) where
  apex := K.functor.obj p.apex
  leftMap := K.functor.map p.leftMap
  rightMap := K.functor.map p.rightMap
  universal := by
    intro T f g
    let a := K.toAdjunction
    obtain ⟨k, ⟨hl, hr⟩, hu⟩ := p.universal (a.homEquiv M T f) (a.homEquiv N T g)
    refine ⟨(a.homEquiv p.apex T).symm k, ⟨?_, ?_⟩, ?_⟩
    · rw [← a.homEquiv_naturality_left_symm, hl, Equiv.symm_apply_apply]
    · rw [← a.homEquiv_naturality_left_symm, hr, Equiv.symm_apply_apply]
    · rintro z ⟨zl, zr⟩
      apply (a.homEquiv p.apex T).injective
      rw [Equiv.apply_symm_apply]
      apply hu
      constructor
      · rw [← a.homEquiv_naturality_left, zl]
      · rw [← a.homEquiv_naturality_left, zr]

/-- Compare two coproducts with the same summands. -/
def compare (p q : UnionCone M N) : p.apex ≅ q.apex where
  hom := p.desc q.leftMap q.rightMap
  inv := q.desc p.leftMap p.rightMap
  hom_inv_id := by
    apply p.ext
    · rw [← Category.assoc, desc_left, desc_left, Category.comp_id]
    · rw [← Category.assoc, desc_right, desc_right, Category.comp_id]
  inv_hom_id := by
    apply q.ext
    · rw [← Category.assoc, desc_left, desc_left, Category.comp_id]
    · rw [← Category.assoc, desc_right, desc_right, Category.comp_id]

theorem compare_left (p q : UnionCone M N) : p.leftMap ≫ (p.compare q).hom = q.leftMap :=
  p.desc_left q.leftMap q.rightMap

theorem compare_right (p q : UnionCone M N) : p.rightMap ≫ (p.compare q).hom = q.rightMap :=
  p.desc_right q.leftMap q.rightMap

end Wormholes.Spatial.Germ.Outward.UnionCone
