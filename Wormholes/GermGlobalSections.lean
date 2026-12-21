module

public import Wormholes.GermAmbientStructure

/-!
# Global sections and germs on the full support

The only open neighborhood of a full support is the entire space.
The action of a global smooth map on its full germ is the given
pullback on global sections.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Pullbacks

open Filter
open scoped Topology

open CategoryTheory Set SectionGerm

universe v u w
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {i j : I}
  {s : Set (X i)} {t : Set (X j)} {hs : IsCompact s} {ht : IsCompact t}

theorem along_univ_bijective (sheaves : StructureSheaves X) (i : I) :
    Function.Bijective (fun x : Sections (sheaves i) ⊤ => along (sheaves := sheaves) x univ) := by
  constructor
  · intro x y e
    obtain ⟨U,hU,h,k,he⟩ := SectionGerm.mk_eq.mp e
    have ht : U = ⊤ := top_unique hU
    subst U
    exact (res_self x).symm.trans (he.trans (res_self y))
  · intro z
    obtain ⟨p,rfl⟩ := z.exists_rep
    have ht : ⊤ ≤ p.domain := p.contains
    exact ⟨res (sheaves i) ht p.value, SectionGerm.mk_eq.mpr
      ⟨⊤,subset_univ _,le_rfl,ht,res_self _⟩⟩

def globalEquiv (sheaves : StructureSheaves X) (i : I) :
    Sections (sheaves i) ⊤ ≃ SectionGerm (sheaves i) univ :=
  Equiv.ofBijective _ (along_univ_bijective sheaves i)

variable (pullbacks : Pullbacks admissibility sheaves)

theorem along_map {f : X i → X j} (hf : ∀ x, admissibility.adm f x)
    (hs : IsCompact s) (ht : IsCompact t) (h : MapsTo f s t) (y : Sections (sheaves j) ⊤) :
    pullbacks.action.pull (Region.map (A := Region.piece admissibility s hs)
      (B := Region.piece admissibility t ht) f h
      (fun _ _ => Eventually.of_forall hf)) (along y t) =
      along (pullbacks.pull (Patch.global hf) y) s := by
  let p := Region.Rep.ofMap (A := Region.piece admissibility s hs) (B := Region.piece admissibility t ht) f h
    (fun _ _ => Eventually.of_forall hf)
  let x : Rep (sheaves j) t := ⟨⊤,subset_univ _,y⟩
  exact pullbacks.onGerm_at p x (subset_univ _) (Patch.global hf)

end Wormholes.Spatial.Germ.Pullbacks
