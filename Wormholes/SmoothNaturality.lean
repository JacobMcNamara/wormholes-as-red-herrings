module

public import Wormholes.SmoothTravel
public import Wormholes.SmoothClosedComponents

/-! # Boundary pairing and closed components under homeomorphisms of pairs -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N}

/-- Restriction of a homeomorphism of pairs to their boundary sets. -/
def boundaryEquiv (f : M ≃ₜ N) (hf : f '' B = C) : B ≃ C :=
  f.toEquiv.subtypeEquiv fun x => by
    change x ∈ B ↔ f x ∈ C
    rw [← hf]
    exact f.injective.mem_set_image.symm

@[simp] theorem boundaryEquiv_apply (f : M ≃ₜ N) (hf : f '' B = C) (x : B) :
    (boundaryEquiv f hf x).val = f x.val := rfl

@[simp] theorem boundaryEquiv_symm_apply (f : M ≃ₜ N) (hf : f '' B = C) (y : C) :
    ((boundaryEquiv f hf).symm y).val = f.symm y.val := rfl

/-- The other endpoint of an interval is carried to the other endpoint. -/
theorem boundaryEquiv_mate (h : Classified B) (k : Classified C)
    (f : M ≃ₜ N) (hf : f '' B = C) (x : B) :
    boundaryEquiv f hf (h.mate x) = k.mate (boundaryEquiv f hf x) := by
  symm
  apply (k.mate_iff (boundaryEquiv f hf x) (boundaryEquiv f hf (h.mate x))).mpr
  refine ⟨fun he => h.mate_ne x ((boundaryEquiv f hf).injective he),?_⟩
  exact f.continuous.mapsTo_connectedComponent x.val (h.mate_mem x)

theorem homeomorph_connectedComponent (f : M ≃ₜ N) (x : M) :
    f '' connectedComponent x = connectedComponent (f x) := by
  simpa [connectedComponentIn_univ] using
    f.image_connectedComponentIn (s := Set.univ) (x := x) (Set.mem_univ x)

/-- The induced equivalence of all connected-component indices. -/
def componentEquiv (f : M ≃ₜ N) : ConnectedComponents M ≃ ConnectedComponents N where
  toFun := f.continuous.connectedComponentsMap
  invFun := f.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    simp
  right_inv c := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    simp

@[simp] theorem componentEquiv_mk (f : M ≃ₜ N) (x : M) :
    componentEquiv f (ConnectedComponents.mk x) = ConnectedComponents.mk (f x) := rfl

theorem componentEquiv_points (f : M ≃ₜ N) (c : ConnectedComponents M) :
    f '' part c = part (componentEquiv f c) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  rw [componentEquiv_mk,part_mk,part_mk]
  exact homeomorph_connectedComponent f x

/-- Restrict the component equivalence to components disjoint from the boundary. -/
def closedEquiv (f : M ≃ₜ N) (hf : f '' B = C) : ClosedPart B ≃ ClosedPart C :=
  (componentEquiv f).subtypeEquiv fun c => by
    change Disjoint (part c) B ↔ Disjoint (part (componentEquiv f c)) C
    rw [← componentEquiv_points,← hf]
    exact (Set.disjoint_image_iff f.injective).symm

theorem closedEquiv_points (f : M ≃ₜ N) (hf : f '' B = C) (c : ClosedPart B) :
    f '' c.points = (closedEquiv f hf c).points :=
  componentEquiv_points f c.val

end Wormholes.SmoothOne
