module

public import Wormholes.GermRegionInclusion
public import Wormholes.GermSection

/-!
# Germs of 𝓧-structures along compact regions

Here 𝓧 is a sheaf of sets. For each ambient space `X i`, `sheaves i` is
the sheaf of 𝓧-structures on its open subsets. An element of `sheaves.At A`
is represented by an 𝓧-structure on a neighborhood of the compact
region A. Two representatives agree as germs if they agree on a
possibly smaller neighborhood.

`Action` specifies pullback on these germs. For the 𝓧-manifolds of
§3.1 the maps in question are germs of local diffeomorphisms.
`Pullbacks.action` constructs this action from pullback on open sets.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}

open TopologicalSpace
universe w

abbrev StructureSheaves (X : I → Type u) [∀ i, TopologicalSpace (X i)] :=
  ∀ i, TopCat.Sheaf (Type w) (TopCat.of (X i))

def StructureSheaves.At (sheaves : StructureSheaves X) (A : Region admissibility) :=
    SectionGerm (sheaves A.index) A.carrier

/-- Contravariant action on germs, agreeing with the given restriction maps. -/
structure Action (admissibility : Rule X) (sheaves : StructureSheaves X) where
  pull : ∀ {A B : Region admissibility}, (A ⟶ B) → sheaves.At B → sheaves.At A
  identity : ∀ (A : Region admissibility) (x : sheaves.At A), pull (𝟙 A) x = x
  comp : ∀ {A B C : Region admissibility} (f : A ⟶ B) (g : B ⟶ C) (x : sheaves.At C),
    pull (f ≫ g) x = pull f (pull g x)
  restrict : ∀ {i : I} {s t : Set (X i)} {hs : IsCompact s} {ht : IsCompact t}
    (h : s ⊆ t) (x : SectionGerm (sheaves i) t),
    pull (Region.incl (hs := hs) (ht := ht) h) x = x.restrict h

end Wormholes.Spatial.Germ
