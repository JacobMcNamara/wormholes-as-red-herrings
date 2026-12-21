module

public import Wormholes.GermLocal
public import Mathlib.Topology.NhdsSet

/-!
# A common ambient space for gluing

The domains of two open embeddings contain the compact regions
K and L. The images of K and L intersect precisely along the
subsets S and T identified by p. The embeddings give the
specified change of coordinates on a neighborhood of S.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open Set
universe u
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S K : Set X} {T L : Set Y} {p : Map S T}

/-- Two open embeddings whose transition map near S agrees with p and which identify no other points of K and L. -/
structure GluingChart (p : Map S T) (K : Set X) (L : Set Y) (Z : Type*) [TopologicalSpace Z] where
  left : OpenPartialHomeomorph X Z
  right : OpenPartialHomeomorph Y Z
  first : K ⊆ left.source
  second : L ⊆ right.source
  cover : ∀ z, z ∈ left.target ∨ z ∈ right.target
  overlap : ∀ x ∈ K, ∀ y ∈ L, left x = right y ↔ x ∈ S ∧ p.partialHomeomorph x = y
  agree : ∀ᶠ x in 𝓝ˢ S, left x = right (p.partialHomeomorph x)

namespace GluingChart

variable (c : GluingChart p K L Z)

theorem gluingSubset_eq (x : X) (hx : x ∈ S) : c.left x = c.right (p.partialHomeomorph x) :=
  c.agree.self_of_nhdsSet x hx

theorem gluingSubset_image : c.left '' S = c.right '' T := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨p.partialHomeomorph x,p.maps hx,(c.gluingSubset_eq x hx).symm⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨p.partialHomeomorph.symm y,p.back hy,
      (c.gluingSubset_eq _ (p.back hy)).trans (congrArg c.right (p.partialHomeomorph.right_inv (p.target hy)))⟩

theorem intersection (hS : S ⊆ K) (hT : T ⊆ L) :
    (c.left '' K) ∩ (c.right '' L) = c.left '' S := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
    exact ⟨x,((c.overlap x hx y hy).mp he.symm).1,rfl⟩
  · exact subset_inter (image_mono hS) (c.gluingSubset_image.subset.trans (image_mono hT))

def support : Set Z := c.left '' K ∪ c.right '' L

theorem compact_left (hK : IsCompact K) : IsCompact (c.left '' K) :=
  hK.image_of_continuousOn (c.left.continuousOn.mono c.first)

theorem compact_right (hL : IsCompact L) : IsCompact (c.right '' L) :=
  hL.image_of_continuousOn (c.right.continuousOn.mono c.second)

theorem compact (hK : IsCompact K) (hL : IsCompact L) : IsCompact c.support :=
  (c.compact_left hK).union (c.compact_right hL)

theorem gluingSubset_interior (hS : S ⊆ K) (hf : ∀ᶠ x in 𝓝ˢ S, x ∈ K ∨ p.partialHomeomorph x ∈ L) :
    c.left '' S ⊆ interior c.support := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_interior_iff_mem_nhds, ← c.left.map_nhds_eq (c.first (hS hx))]
  change ∀ᶠ y in 𝓝 x, c.left y ∈ c.support
  filter_upwards [eventually_nhdsSet_iff_forall.mp hf x hx,
    eventually_nhdsSet_iff_forall.mp c.agree x hx] with y hy ey
  rcases hy with hy|hy
  · exact Or.inl ⟨y,hy,rfl⟩
  · exact Or.inr ⟨p.partialHomeomorph y,hy,ey.symm⟩

end GluingChart

end Wormholes.Spatial.Germ
