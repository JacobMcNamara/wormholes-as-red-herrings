module

public import Wormholes.SmoothTravel
public import Wormholes.SmoothClosedComponents

/-! # Disjoint sums of boundaries, charts, and connected components -/

@[expose] public noncomputable section

namespace Set

/-- Disjoint union of two subsets, as a subset of the sum of their carriers. -/
def disjSum {M N : Type*} (B : Set M) (C : Set N) : Set (M ⊕ N) :=
  Sum.inl '' B ∪ Sum.inr '' C

@[simp] theorem inl_mem_disjSum {M N : Type*} (B : Set M) (C : Set N) (x : M) :
    Sum.inl x ∈ B.disjSum C ↔ x ∈ B := by simp [disjSum]

@[simp] theorem inr_mem_disjSum {M N : Type*} (B : Set M) (C : Set N) (x : N) :
    Sum.inr x ∈ B.disjSum C ↔ x ∈ C := by simp [disjSum]

@[simp] theorem inl_preimage_disjSum {M N : Type*} (B : Set M) (C : Set N) :
    Sum.inl ⁻¹' B.disjSum C = B := by ext; simp

@[simp] theorem inr_preimage_disjSum {M N : Type*} (B : Set M) (C : Set N) :
    Sum.inr ⁻¹' B.disjSum C = C := by ext; simp

end Set

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical

/-- Boundary points of a disjoint union, with their summand retained. -/
def boundarySumEquiv {M N : Type*} (B : Set M) (C : Set N) : B ⊕ C ≃ B.disjSum C where
  toFun
    | .inl x => ⟨.inl x.val, by simp⟩
    | .inr x => ⟨.inr x.val, by simp⟩
  invFun x := match x with
    | ⟨.inl x, hx⟩ => .inl ⟨x, by simpa using hx⟩
    | ⟨.inr x, hx⟩ => .inr ⟨x, by simpa using hx⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨x | x, hx⟩ <;> rfl

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem connectedComponent_inl (x : M) :
    connectedComponent (Sum.inl x : M ⊕ N) = Sum.inl '' connectedComponent x := by
  refine Subset.antisymm ?_ (continuous_inl.image_connectedComponent_subset x)
  intro z hz
  have hs : connectedComponent (Sum.inl x : M ⊕ N) ⊆ Set.range Sum.inl :=
    isClopen_range_inl.connectedComponent_subset ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hs hz
  let r : M ⊕ N → M := Sum.elim id (fun _ => x)
  have hr : Continuous r := continuous_id.sumElim continuous_const
  exact ⟨y, hr.mapsTo_connectedComponent (Sum.inl x) hz, rfl⟩

theorem connectedComponent_inr (x : N) :
    connectedComponent (Sum.inr x : M ⊕ N) = Sum.inr '' connectedComponent x := by
  refine Subset.antisymm ?_ (continuous_inr.image_connectedComponent_subset x)
  intro z hz
  have hs : connectedComponent (Sum.inr x : M ⊕ N) ⊆ Set.range Sum.inr :=
    isClopen_range_inr.connectedComponent_subset ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hs hz
  let r : M ⊕ N → N := Sum.elim (fun _ => x) id
  have hr : Continuous r := continuous_const.sumElim continuous_id
  exact ⟨y, hr.mapsTo_connectedComponent (Sum.inr x) hz, rfl⟩

namespace ChartArc

/-- Transport an arc along an open embedding. -/
def mapOpen (a : ChartArc M) (f : M → N) (hf : IsOpenEmbedding f) : ChartArc N where
  lo := a.lo
  hi := a.hi
  lt := a.lt
  path := ⟨f ∘ a.path, hf.continuous.comp a.path.continuous⟩
  embedding := hf.isEmbedding.comp a.embedding
  open_middle := by
    change IsOpen ((f ∘ a.path) '' _)
    rw [Set.image_comp]
    exact hf.isOpenMap _ a.open_middle

@[simp] theorem mapOpen_left (a : ChartArc M) (f : M → N) (hf : IsOpenEmbedding f) :
    (a.mapOpen f hf).left = f a.left := rfl

@[simp] theorem mapOpen_right (a : ChartArc M) (f : M → N) (hf : IsOpenEmbedding f) :
    (a.mapOpen f hf).right = f a.right := rfl

theorem mapOpen_range (a : ChartArc M) (f : M → N) (hf : IsOpenEmbedding f) :
    Set.range (a.mapOpen f hf).path = f '' Set.range a.path := by
  change Set.range (f ∘ a.path) = _
  exact Set.range_comp _ _

end ChartArc

theorem Segment.mapOpen {B D : Set M} {B' : Set N} (h : Segment B D)
    (f : M → N) (hf : IsOpenEmbedding f) (hb : f ⁻¹' B' = B) :
    Segment B' (f '' D) := by
  obtain ⟨a, rfl, ha⟩ := h
  refine ⟨a.mapOpen f hf, (a.mapOpen_range f hf).symm, ?_⟩
  rw [← Set.image_inter_preimage, hb, ha]
  simp

theorem Loop.mapOpen {B D : Set M} {B' : Set N} (h : Loop B D)
    (f : M → N) (hf : IsOpenEmbedding f) (hb : f ⁻¹' B' = B) :
    Loop B' (f '' D) := by
  obtain ⟨a, b, hab, hba, hi, hd, hdis⟩ := h
  refine ⟨a.mapOpen f hf, b.mapOpen f hf, congrArg f hab, congrArg f hba, ?_, ?_, ?_⟩
  · rw [a.mapOpen_range, b.mapOpen_range, ← Set.image_inter hf.injective, hi]
    simp
  · rw [hd, Set.image_union, a.mapOpen_range, b.mapOpen_range]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hy
    apply Set.disjoint_left.mp hdis hx
    change x ∈ f ⁻¹' B' at hy
    rwa [hb] at hy

end Wormholes.SmoothOne
