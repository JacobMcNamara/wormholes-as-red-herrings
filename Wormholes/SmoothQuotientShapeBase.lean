module

public import Wormholes.SmoothGlueParts

/-! # Embedded arcs away from an endpoint identification -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Set Topology
open scoped Classical

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)

theorem saturated_of_away {D : Set M} (ha : a.val ∉ D) (hb : b.val ∉ D) :
    gluing.quotientMap ⁻¹' (gluing.quotientMap '' D) = D := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases (gluing.fiber y x).mp hxy with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact h ▸ hy
    · exact (ha (h ▸ hy)).elim
    · exact (hb (h ▸ hy)).elim
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem injOn_of_away_left {D : Set M} (ha : a.val ∉ D) : Set.InjOn gluing.quotientMap D := by
  intro x hx y hy hxy
  rcases (gluing.fiber x y).mp hxy with h | ⟨h, _⟩ | ⟨_, h⟩
  · exact h
  · exact (ha (h ▸ hx)).elim
  · exact (ha (h ▸ hy)).elim

theorem injOn_of_away_right {D : Set M} (hb : b.val ∉ D) : Set.InjOn gluing.quotientMap D := by
  intro x hx y hy hxy
  rcases (gluing.fiber x y).mp hxy with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact (hb (h ▸ hy)).elim
  · exact (hb (h ▸ hx)).elim

variable [CompactSpace M] [T2Space N]

theorem open_image_of_away {D : Set M} (ho : IsOpen D)
    (ha : a.val ∉ D) (hb : b.val ∉ D) : IsOpen (gluing.quotientMap '' D) := by
  apply (IsQuotientMap.of_surjective_continuous gluing.onto gluing.cont).isOpen_preimage.mp
  rwa [gluing.saturated_of_away ha hb]

/-- An embedded interval descends whenever its range is not folded and its
open middle misses the two identified endpoints. -/
def mapArc (c : ChartArc M) (hinj : Set.InjOn gluing.quotientMap (Set.range c.path))
    (ha : a.val ∉ c.middle) (hb : b.val ∉ c.middle) : ChartArc N where
  lo := c.lo
  hi := c.hi
  lt := c.lt
  path := ⟨gluing.quotientMap ∘ c.path, gluing.cont.comp c.path.continuous⟩
  embedding := ((gluing.cont.comp c.path.continuous).isClosedEmbedding (by
    intro x y hxy
    exact c.embedding.injective (hinj ⟨x, rfl⟩ ⟨y, rfl⟩ hxy))).isEmbedding
  open_middle := by
    change IsOpen ((gluing.quotientMap ∘ c.path) '' _)
    rw [Set.image_comp]
    exact gluing.open_image_of_away c.open_middle ha hb

@[simp] theorem mapArc_left (c : ChartArc M) (hinj : Set.InjOn gluing.quotientMap (Set.range c.path))
    (ha : a.val ∉ c.middle) (hb : b.val ∉ c.middle) :
    (gluing.mapArc c hinj ha hb).left = gluing.quotientMap c.left := rfl

@[simp] theorem mapArc_right (c : ChartArc M) (hinj : Set.InjOn gluing.quotientMap (Set.range c.path))
    (ha : a.val ∉ c.middle) (hb : b.val ∉ c.middle) :
    (gluing.mapArc c hinj ha hb).right = gluing.quotientMap c.right := rfl

theorem mapArc_range (c : ChartArc M) (hinj : Set.InjOn gluing.quotientMap (Set.range c.path))
    (ha : a.val ∉ c.middle) (hb : b.val ∉ c.middle) :
    Set.range (gluing.mapArc c hinj ha hb).path = gluing.quotientMap '' Set.range c.path := by
  change Set.range (gluing.quotientMap ∘ c.path) = _
  exact Set.range_comp _ _

theorem mapArc_middle (c : ChartArc M) (hinj : Set.InjOn gluing.quotientMap (Set.range c.path))
    (ha : a.val ∉ c.middle) (hb : b.val ∉ c.middle) :
    (gluing.mapArc c hinj ha hb).middle = gluing.quotientMap '' c.middle := by
  change (gluing.quotientMap ∘ c.path) '' _ = _
  exact Set.image_comp _ _ _

end Wormholes.SmoothOne.Glue
