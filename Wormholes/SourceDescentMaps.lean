module

public import Wormholes.SourceDescentVertical
public import Wormholes.SourceCartesian

/-!
# Descending maps over a prescribed base arrow

The Cartesian lift pulls the target back to the covered base. Its
uniqueness preserves the matching condition on every overlap, so
vertical descent applies to the resulting local maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Indexed

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe v u v' u' w
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  [∀ T : C, IsGroupoid (F.obj (.mk (op T)))]

private theorem cancel_over {L M N : F.CoGrothendieck} (g : M ⟶ N) {a b : L ⟶ M}
    (e : a.base = b.base) (h : a ≫ g = b ≫ g) : a = b :=
  (factor_base (a ≫ g) g a.base rfl).unique ⟨rfl, rfl⟩ ⟨e.symm, h.symm⟩

variable {I : Type w} {S : C} {X : I → C} {f : ∀ i, X i ⟶ S} (D : F.DescentData f)
  {J : GrothendieckTopology C} [F.IsStack J] {z : F.obj (.mk (op S))}

theorem descend (hf : Sieve.ofArrows X f ∈ J S)
    (t : ∀ i, patch D i ⟶ (.mk S z : F.CoGrothendieck))
    (bt : ∀ i, (t i).base = f i) (ht : Matches D t)
    (Y : F.CoGrothendieck) (h : S ⟶ Y.base) (s : ∀ i, patch D i ⟶ Y)
    (bs : ∀ i, (s i).base = f i ≫ h) (hs : Matches D s) :
    ∃! a : (.mk S z : F.CoGrothendieck) ⟶ Y, a.base = h ∧ ∀ i, t i ≫ a = s i := by
  let w := (F.map h.op.toLoc).toFunctor.obj Y.fiber
  let Z : F.CoGrothendieck := .mk S w
  let g : Z ⟶ Y := cartesianLift (F := F) Y.fiber h
  have d (i : I) := factor_base (s i) g (f i) (bs i).symm
  let l (i : I) := (d i).choose
  have bl (i : I) : (l i).base = f i := (d i).choose_spec.1.1
  have el (i : I) : l i ≫ g = s i := (d i).choose_spec.1.2
  have hl : Matches D l := by
    intro O i j p q e
    apply cancel_over g
    · change p ≫ (l i).base = q ≫ (l j).base
      rw [bl, bl, e]
    · rw [Category.assoc, Category.assoc, el, el]
      exact hs i j p q e
  obtain ⟨a, ha, hu⟩ := vertical D hf t l bt bl ht hl
  refine ⟨(ι F S).map a ≫ g, ⟨?_, ?_⟩, ?_⟩
  · exact Category.id_comp h
  · intro i
    erw [← Category.assoc, ha, el]
  rintro k ⟨bk, hk⟩
  obtain ⟨b, hb⟩ := (homOverEquiv (X := .mk S z) (Y := Y) h).surjective ⟨k, bk⟩
  have eb : (ι F S).map b ≫ g = k :=
    (homOver_factor (X := .mk S z) (Y := Y) h b).symm.trans (congrArg Subtype.val hb)
  have e : b = a := by
    apply hu
    intro i
    apply cancel_over g
    · change (t i).base ≫ 𝟙 S = (l i).base
      rw [Category.comp_id, bt, bl]
    · erw [Category.assoc, eb, hk, el]
  rw [← eb, e]
  rfl

end Wormholes.Source.Indexed
