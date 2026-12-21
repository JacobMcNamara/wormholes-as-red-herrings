module

public import Wormholes.SpatialGluingAndUnion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Self-gluing from two pushouts

Suppose two pieces have already been joined along one interface. Joining
the same pieces along the union of that interface and a second one
coequalizes the two maps of the second interface into the first pushout.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe e h

variable {E : Type e} [Category.{h} E] {A B C D M Q : E}
  {a : C ⟶ A} {b : C ⟶ B} {i : A ⟶ M} {j : B ⟶ M}
  {s : D ⟶ A} {t : D ⟶ B} {f g : D ⟶ M} {l : A ⟶ Q} {r : B ⟶ Q}

theorem loop_pushout (u : UnionCone C D) {p : u.apex ⟶ A} {q : u.apex ⟶ B}
    (h : IsPushout a b i j) (hs : s ≫ i = f) (ht : t ≫ j = g)
    (pa : u.leftMap ≫ p = a) (ps : u.rightMap ≫ p = s) (qb : u.leftMap ≫ q = b) (qt : u.rightMap ≫ q = t)
    (k : IsPushout p q l r) :
    ∃ m : M ⟶ Q, i ≫ m = l ∧ j ≫ m = r ∧ f ≫ m = g ≫ m ∧
      ∀ {T : E} (z : M ⟶ T), f ≫ z = g ≫ z → ∃! w : Q ⟶ T, m ≫ w = z := by
  have hc : a ≫ l = b ≫ r := by
    rw [← pa, ← qb, Category.assoc, Category.assoc, k.w]
  obtain ⟨m,hl,hr⟩ := h.exists_desc l r hc
  refine ⟨m,hl,hr,?_,?_⟩
  · rw [← hs, ← ht, Category.assoc, Category.assoc, hl, hr, ← ps, ← qt,
      Category.assoc, Category.assoc, k.w]
  · intro T z hz
    have he : p ≫ i ≫ z = q ≫ j ≫ z := by
      apply u.ext
      · rw [← Category.assoc, ← Category.assoc u.leftMap, pa, qb, ← Category.assoc,
          ← Category.assoc b, h.w]
      · rw [← Category.assoc, ← Category.assoc u.rightMap, ps, qt, ← Category.assoc,
          ← Category.assoc t, hs, ht, hz]
    obtain ⟨w,wl,wr⟩ := k.exists_desc (i ≫ z) (j ≫ z) he
    refine ⟨w,h.hom_ext ?_ ?_,?_⟩
    · rw [← Category.assoc,hl,wl]
    · rw [← Category.assoc,hr,wr]
    · intro v hv
      apply k.hom_ext
      · rw [wl,← hl,Category.assoc,hv]
      · rw [wr,← hr,Category.assoc,hv]

end Wormholes.Spatial.Germ.Outward
