module

public import Wormholes.GermRegionCategory

/-!
# Restricting a germ to a compact piece

The inclusion is the identity on an ambient neighborhood. In
particular composing with it restricts the source of a germ without
changing its representative function.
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

def piece (admissibility : Rule X) {i : I} (s : Set (X i)) (hs : IsCompact s) : Region admissibility :=
  ⟨i,s,hs⟩

def incl (h : s ⊆ t) : piece admissibility s hs ⟶ piece admissibility t ht :=
  map id (fun _ hx => h hx) fun _ _ => Eventually.of_forall admissibility.identity

theorem incl_comp (h : s ⊆ t) (k : t ⊆ u) :
    incl (admissibility := admissibility) (hs := hs) (ht := ht) h ≫ incl (ht := hu) k = incl (h.trans k) := by
  apply mk_eq.mpr
  intro x _
  exact EventuallyEq.rfl

theorem incl_self :
    incl (admissibility := admissibility) (hs := hs) (ht := hs) (Subset.refl s) =
      𝟙 (piece admissibility s hs) := rfl

theorem incl_mk_iff (h : s ⊆ t) (k : s ⊆ u)
    (p : Rep (piece admissibility t ht) A) (q : Rep (piece admissibility u hu) A) :
    incl (hs := hs) h ≫ mk p = incl k ≫ mk q ↔
      ∀ x ∈ s, p.run =ᶠ[𝓝 x] q.run := by
  unfold incl map
  rw [mk_comp, mk_comp, mk_eq]
  rfl

theorem restrict_iff (h : s ⊆ t)
    (p : Rep (piece admissibility t ht) A) (q : Rep (piece admissibility s hs) A) :
    incl h ≫ mk p = mk q ↔ ∀ x ∈ s, p.run =ᶠ[𝓝 x] q.run := by
  unfold incl map
  rw [mk_comp, mk_eq]
  rfl

theorem joint (h : s ⊆ u) (k : t ⊆ u) (e : s ∪ t = u)
    {f g : piece admissibility u hu ⟶ A} (hf : incl (hs := hs) h ≫ f = incl h ≫ g)
    (hg : incl (hs := ht) k ≫ f = incl k ≫ g) : f = g := by
  obtain ⟨p,rfl⟩ := presentation f
  obtain ⟨q,rfl⟩ := presentation g
  apply mk_eq.mpr
  intro x hx
  rcases (show x ∈ s ∪ t from e.symm ▸ (show x ∈ u from hx)) with hx'|hx'
  · exact (incl_mk_iff h h p q).mp hf x hx'
  · exact (incl_mk_iff k k p q).mp hg x hx'

end Wormholes.Spatial.Germ.Region
