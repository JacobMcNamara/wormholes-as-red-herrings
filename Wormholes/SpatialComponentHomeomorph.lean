module

public import Wormholes.SpatialDecomposition
public import Wormholes.SpatialDisjointUnionHomeomorph
public import Wormholes.SpatialStructural
public import Wormholes.SpatialHomeomorphEquivalences

/-! # Component relabelings are exactly homeomorphisms of finite-component spaces -/

@[expose] public noncomputable section

namespace Wormholes.Spatial

open CategoryTheory

universe u

/-- A topological space presented as the finite family of its connected pieces. -/
def topBoundary (M : Type u) [TopologicalSpace M] [Finite (ConnectedComponents M)] :
    Boundary.{u} TopCat.{u} where
  Index := ConnectedComponents M
  piece c := TopCat.of (Piece M c)

variable (M N : Type u) [TopologicalSpace M] [TopologicalSpace N]
  [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]

/-- Full piece isomorphisms, together with a component permutation, recover
precisely all homeomorphisms of the underlying spaces. -/
def topEquiv : (topBoundary M).ComponentwiseIso (topBoundary N) ≃ (M ≃ₜ N) :=
  (Boundary.relabelEquiv (topBoundary M) (topBoundary N)).trans
    ((Equiv.sigmaCongrRight (fun (e : ConnectedComponents M ≃ ConnectedComponents N) =>
      Equiv.piCongrRight (fun (c : ConnectedComponents M) =>
      isoHomeoEquiv ((topBoundary M).piece c) ((topBoundary N).piece (e c))))).trans
      ((sigmaEquiv (Piece M) (Piece N)).trans
        (homeoConjugate (assemble M) (assemble N))))

@[simp] theorem topEquiv_apply
    (f : (topBoundary M).ComponentwiseIso (topBoundary N)) (x : M) :
    topEquiv M N f x =
      (TopCat.homeoOfIso (f.onPiece (ConnectedComponents.mk x)) ⟨x, rfl⟩).val := by
  rfl

/-- The assembled map restricts on each source component to its prescribed
piece isomorphism. -/
theorem topEquiv_apply_piece (f : (topBoundary M).ComponentwiseIso (topBoundary N))
    (c : ConnectedComponents M) (x : Piece M c) :
    topEquiv M N f x.val = (TopCat.homeoOfIso (f.onPiece c) x).val := by
  rcases x with ⟨x, rfl⟩
  rfl

theorem topEquiv_component (f : (topBoundary M).ComponentwiseIso (topBoundary N))
    (c : ConnectedComponents M) (x : Piece M c) :
    ConnectedComponents.mk (topEquiv M N f x.val) = f.indexEquiv c := by
  rw [topEquiv_apply_piece]
  exact (TopCat.homeoOfIso (f.onPiece c) x).property

theorem topEquiv_symm_component (f : M ≃ₜ N) (x : M) :
    ((topEquiv M N).symm f).indexEquiv (ConnectedComponents.mk x) =
      ConnectedComponents.mk (f x) := by
  have he := topEquiv_component M N ((topEquiv M N).symm f)
    (ConnectedComponents.mk x) ⟨x, rfl⟩
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

theorem topEquiv_symm_apply_piece (f : M ≃ₜ N)
    (c : ConnectedComponents M) (x : Piece M c) :
    (TopCat.homeoOfIso (((topEquiv M N).symm f).onPiece c) x).val = f x.val := by
  have he := topEquiv_apply_piece M N ((topEquiv M N).symm f) c x
  simpa only [Equiv.apply_symm_apply] using he.symm

end Wormholes.Spatial
