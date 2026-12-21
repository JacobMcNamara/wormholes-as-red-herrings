module

public import Wormholes.GermXStructure
public import Wormholes.GermRegionEmpty
public import Wormholes.GermSectionEmpty

/-!
# Empty regions with 𝓧-structures

The unique morphism out of an empty region preserves the
𝓧-structure, since there is just one germ along the empty set.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion

open CategoryTheory

universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}

def fromEmpty (A : StructuredRegion action) (h : A.region.carrier = ∅) (B : StructuredRegion action) : A ⟶ B :=
  ⟨Region.fromEmpty A.region h B.region,
    (SectionGerm.subsingleton_of_empty (F := sheaves A.region.index) h).elim _ _⟩

theorem initial (A : StructuredRegion action) (h : A.region.carrier = ∅) (B : StructuredRegion action) :
    Nonempty (A ⟶ B) ∧ Subsingleton (A ⟶ B) :=
  ⟨⟨fromEmpty A h B⟩,⟨fun f g => hom_ext ((Region.initial A.region h B.region).2.elim
    f.val g.val)⟩⟩

end Wormholes.Spatial.Germ.StructuredRegion
