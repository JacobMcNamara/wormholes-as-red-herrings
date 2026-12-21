module

public import Wormholes.SmoothDiagramMap
public import Wormholes.SmoothFrameLoop

/-!
# Identifying two boundary points and retaining all others
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

variable {N : Type*} [TopologicalSpace N] {B : Set M} {C : Set N}

/-- A continuous surjection identifying exactly two specified boundary points.
The target boundary is identified with the remaining source boundary. -/
structure Glue (B : Set M) (C : Set N) (a b : B) where
  ne : a ≠ b
  quotientMap : M → N
  cont : Continuous quotientMap
  onto : Function.Surjective quotientMap
  fiber : ∀ x y, quotientMap x = quotientMap y ↔ x = y ∨ (x = a.val ∧ y = b.val) ∨ (x = b.val ∧ y = a.val)
  boundaryEmbedding : C ↪ B
  keep : ∀ x, x ∈ Set.range boundaryEmbedding ↔ x ≠ a ∧ x ≠ b
  boundary : ∀ x : C, quotientMap (boundaryEmbedding x).val = x.val

namespace Glue
variable {a b : B} (gluing : Glue B C a b)

theorem seam : gluing.quotientMap a.val = gluing.quotientMap b.val := (gluing.fiber _ _).mpr (Or.inr
    (Or.inl ⟨rfl,rfl⟩))

theorem away (x : C) : gluing.boundaryEmbedding x ≠ a ∧ gluing.boundaryEmbedding x ≠ b :=
    (gluing.keep _).mp ⟨x,rfl⟩

theorem boundary_iff (x : M) : gluing.quotientMap x ∈ C ↔ x ∈ B ∧ x ≠ a.val ∧ x ≠ b.val := by
  constructor
  · intro hx
    let y : C := ⟨gluing.quotientMap x,hx⟩
    obtain ⟨hl,hr⟩ := gluing.away y
    have hl' : (gluing.boundaryEmbedding y).val ≠ a.val := fun h => hl (Subtype.ext h)
    have hr' : (gluing.boundaryEmbedding y).val ≠ b.val := fun h => hr (Subtype.ext h)
    have hh : (gluing.boundaryEmbedding y).val = x :=
      ((gluing.fiber _ x).mp (gluing.boundary y)).resolve_right (by tauto)
    exact hh ▸ And.intro (gluing.boundaryEmbedding y).property (And.intro hl' hr')
  · rintro ⟨hx,hl,hr⟩
    obtain ⟨y,hy⟩ := (gluing.keep ⟨x,hx⟩).mpr
      ⟨fun h => hl (congrArg Subtype.val h),fun h => hr (congrArg Subtype.val h)⟩
    have he : gluing.quotientMap x = y.val := by simpa only [hy] using gluing.boundary y
    rw [he]
    exact y.property

end Glue

end Wormholes.SmoothOne
