module

public import Wormholes.GermXStructureGlue

/-!
# Fields on an entire ambient manifold

A global 𝓧-structure gives a compatible family of germs along all compact
sets. A global change preserving the sections induces a morphism
on every pair of compact sets it carries one into the other.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open CategoryTheory Set SectionGerm

universe v u w
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {i j : I}
  {s : Set (X i)} {t : Set (X j)} {hs : IsCompact s} {ht : IsCompact t}

theorem Patch.global {f : X i → X j} (h : ∀ x, admissibility.adm f x) :
    Patch admissibility ⊤ ⊤ (some ∘ f) :=
  fun x _ => ⟨f,EventuallyEq.rfl,mem_univ _,h x⟩

namespace Pullbacks

variable (pullbacks : Pullbacks admissibility sheaves)

def along (x : Sections (sheaves i) ⊤) (s : Set (X i)) : SectionGerm (sheaves i) s :=
  SectionGerm.mk ⟨⊤,subset_univ _,x⟩

theorem along_restrict (x : Sections (sheaves i) ⊤) {r : Set (X i)} (h : r ⊆ s) :
    (along x s).restrict h = along x r := rfl

def block (x : Sections (sheaves i) ⊤) (hs : IsCompact s) : StructuredRegion pullbacks.action :=
  StructuredRegion.piece pullbacks.action hs (along x s)

def inclusion (x : Sections (sheaves i) ⊤) {u : Set (X i)} {hu : IsCompact u} (h : s ⊆ u) :
    pullbacks.block x hs ⟶ pullbacks.block x hu :=
  StructuredRegion.incl h (along_restrict _ h)

def onBlock (x : Sections (sheaves i) ⊤) (y : Sections (sheaves j) ⊤) {f : X i → X j}
    (h : ∀ u, admissibility.adm f u) (e : pullbacks.pull (Patch.global h) y = x)
    (hf : MapsTo f s t) : pullbacks.block x hs ⟶ pullbacks.block y ht := by
  let p : Region.Rep (Region.piece admissibility s hs) (Region.piece admissibility t ht) :=
    Region.Rep.ofMap f hf fun _ _ => Eventually.of_forall h
  refine ⟨Region.mk p,?_⟩
  let a : SectionGerm.Rep (sheaves j) t := ⟨⊤,subset_univ _,y⟩
  refine (pullbacks.onGerm_at p a (subset_univ _) (Patch.global h)).trans ?_
  exact congrArg (fun z => along (sheaves := sheaves) z s) e

theorem block_pushout [T2Space (X i)] {t u v : Set (X i)}
    (x : Sections (sheaves i) ⊤) (hs : IsCompact s) (ht : IsCompact t)
    (hu : IsCompact u) (hv : IsCompact v)
    (l : s ⊆ u) (r : t ⊆ u) (e : s ∪ t = u)
    (a : v ⊆ s) (b : v ⊆ t) (d : s ∩ t = v) :
    IsPushout (pullbacks.inclusion x (hs := hv) (hu := hs) a)
      (pullbacks.inclusion x (hu := ht) b) (pullbacks.inclusion x (hu := hu) l) (pullbacks.inclusion x r) :=
  StructuredRegion.restricted_pushout pullbacks.action hu (along x u) hs ht hv l r e a b d

end Pullbacks

end Wormholes.Spatial.Germ
