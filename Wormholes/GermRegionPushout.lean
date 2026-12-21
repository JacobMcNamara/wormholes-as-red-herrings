module

public import Wormholes.GermRegionGlue
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The categorical pushout of two compact pieces

Any two compact subsets in a Hausdorff ambient manifold form a
pushout over their intersection in the category of admissible germs.
The maps agree on a neighborhood along the gluing locus.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}
  {i : I} {s t u v : Set (X i)} {hs : IsCompact s} {ht : IsCompact t}
  {hu : IsCompact u} {hv : IsCompact v}

variable [T2Space (X i)]

open CategoryTheory.Limits

theorem pushout_of_unique {E : Type*} [Category E] {N L R M : E}
    {x : N ⟶ L} {y : N ⟶ R} {l : L ⟶ M} {r : R ⟶ M} (w : x ≫ l = y ≫ r)
    (gl : ∀ {T : E} (f : L ⟶ T) (g : R ⟶ T), x ≫ f = y ≫ g →
      ∃! k : M ⟶ T, l ≫ k = f ∧ r ≫ k = g) : IsPushout x y l r := by
  let h (s : PushoutCocone x y) := gl s.inl s.inr s.condition
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun s => (h s).choose) (fun s => (h s).choose_spec.1.1)
    (fun s => (h s).choose_spec.1.2) (fun s m p q => (h s).choose_spec.2 m ⟨p,q⟩))

theorem pushout (l : s ⊆ u) (r : t ⊆ u) (e : s ∪ t = u)
    (a : v ⊆ s) (b : v ⊆ t) (d : s ∩ t = v) :
    IsPushout (incl (admissibility := admissibility) (hs := hv) (ht := hs) a) (incl (ht := ht) b)
      (incl (ht := hu) l) (incl r) := by
  apply pushout_of_unique
  · rw [incl_comp, incl_comp]
  · exact fun f g => glue_along l r e a b d f g

end Wormholes.Spatial.Germ.Region
