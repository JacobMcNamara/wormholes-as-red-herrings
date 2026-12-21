module

public import Wormholes.PartialComposition
public import Wormholes.Cylinders

/-!
# Partial gluing from naturality of partial duality

Fix x : X → A ⊔ C and g : C → E. For every f : A → B, dualizing the E
output of (f ⊔ g) ∘ x gives f ∘ z for a single z independent of f and B.
The analogous statement applies to the first output. Cutting off positive
cylinders lets us use these identities without an identity bordism.
-/

@[expose] public section

namespace Wormholes.TracePairingData.TensorData.PartialComposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {disjointUnion :
    bordisms.TensorData}

/-- The disjoint union law for cylinders and naturality of partial
duality in each output separately. -/
structure Naturality (partialComposition : disjointUnion.PartialComposition) (cylinders :
    bordisms.CylinderSemigroup) : Prop where
  cyl_pair : ∀ A C t, 0 < t →
    cylinders.cyl (disjointUnion.obj A C) t = disjointUnion.pair (cylinders.cyl A t) (cylinders.cyl C t)
  dualizeRightOutput_pair : ∀ {X A C E} (g : bordisms.Hom C E) (x : bordisms.Hom X (disjointUnion.obj A C)),
    ∃ z : bordisms.Hom (partialComposition.inputWithRightDual X E) A, ∀ B (f : bordisms.Hom A B),
      partialComposition.dualizeRightOutput X B E (bordisms.comp (disjointUnion.pair f g) x) = bordisms.comp f z
  dualizeLeftOutput_pair : ∀ {X A B C} (f : bordisms.Hom A B) (x : bordisms.Hom X (disjointUnion.obj A C)),
    ∃ z : bordisms.Hom (partialComposition.inputWithLeftDual X B) C, ∀ E (g : bordisms.Hom C E),
      partialComposition.dualizeLeftOutput X B E (bordisms.comp (disjointUnion.pair f g) x) = bordisms.comp g z

variable {partialComposition : disjointUnion.PartialComposition} {cylinders : bordisms.CylinderSemigroup}

namespace Naturality

variable (h : partialComposition.Naturality cylinders) {X A B C E M N : Obj}

include h

/-- After a disjoint union, the left action extends the first arrow. -/
theorem composeLeft_pair (f : bordisms.Hom B M) (a : bordisms.Hom A B) (b : bordisms.Hom C E)
    (x : bordisms.Hom X (disjointUnion.obj A C)) :
    partialComposition.composeLeft f (bordisms.comp (disjointUnion.pair a b) x) =
      bordisms.comp (disjointUnion.pair (bordisms.comp f a) b) x := by
  obtain ⟨z, hz⟩ := h.dualizeRightOutput_pair b x
  apply (partialComposition.dualizeRightOutput X M E).injective
  rw [composeLeft, Equiv.apply_symm_apply, hz, hz, bordisms.assoc]

/-- After a disjoint union, the right action extends the second arrow. -/
theorem composeRight_pair (g : bordisms.Hom E N) (a : bordisms.Hom A B) (b : bordisms.Hom C E)
    (x : bordisms.Hom X (disjointUnion.obj A C)) :
    partialComposition.composeRight g (bordisms.comp (disjointUnion.pair a b) x) =
      bordisms.comp (disjointUnion.pair a (bordisms.comp g b)) x := by
  obtain ⟨z, hz⟩ := h.dualizeLeftOutput_pair a x
  apply (partialComposition.dualizeLeftOutput X B N).injective
  rw [composeRight, Equiv.apply_symm_apply, hz, hz, bordisms.assoc]

/-- Every two-output bordism has an outer pair of positive cylinders. -/
theorem cut_pair (x : bordisms.Hom X (disjointUnion.obj A C)) :
    ∃ t : ℝ, 0 < t ∧ ∃ y : bordisms.Hom X (disjointUnion.obj A C),
      bordisms.comp (disjointUnion.pair (cylinders.cyl A t) (cylinders.cyl C t)) y = x := by
  obtain ⟨t, ht, y, hy⟩ := cylinders.cut x
  exact ⟨t, ht, y, by rw [← h.cyl_pair A C t ht, hy]⟩

/-- Partial duality and cutting off positive cylinders imply the four gluing identities. -/
theorem gluing : partialComposition.Gluing where
  composeLeft_composeRight f g x := by
    obtain ⟨t, _, y, rfl⟩ := h.cut_pair x
    rw [h.composeRight_pair, h.composeLeft_pair, disjointUnion.interchange, bordisms.assoc]
  composeRight_composeLeft f g x := by
    obtain ⟨t, _, y, rfl⟩ := h.cut_pair x
    rw [h.composeLeft_pair, h.composeRight_pair, disjointUnion.interchange, bordisms.assoc]
  composeLeft_comp f x y := by
    obtain ⟨t, _, z, rfl⟩ := h.cut_pair x
    rw [bordisms.assoc, h.composeLeft_pair, h.composeLeft_pair, bordisms.assoc]
  composeRight_comp g x y := by
    obtain ⟨t, _, z, rfl⟩ := h.cut_pair x
    rw [bordisms.assoc, h.composeRight_pair, h.composeRight_pair, bordisms.assoc]

end Naturality

/-- With disjoint-union cylinders fixed, naturality and gluing are
equivalent. For the converse, first glue only the spectator arrow. -/
theorem naturality_iff_gluing (hcyl : ∀ A C t, 0 < t →
    cylinders.cyl (disjointUnion.obj A C) t = disjointUnion.pair (cylinders.cyl A t) (cylinders.cyl C t)) :
    partialComposition.Naturality cylinders ↔ partialComposition.Gluing := by
  refine ⟨Naturality.gluing, fun h => ⟨hcyl, ?_, ?_⟩⟩
  · intro X A C E g x
    refine ⟨partialComposition.dualizeRightOutput X A E (partialComposition.composeRight g x), fun B f => ?_⟩
    rw [← h.composeLeft_composeRight, composeLeft, Equiv.apply_symm_apply]
  · intro X A B C f x
    refine ⟨partialComposition.dualizeLeftOutput X B C (partialComposition.composeLeft f x), fun E g => ?_⟩
    rw [← h.composeRight_composeLeft, composeRight, Equiv.apply_symm_apply]

end Wormholes.TracePairingData.TensorData.PartialComposition
