module

public import Wormholes.OrthogonalHilbertTriples
public import Wormholes.QFTOnImages

/-!
# Triple tensor decompositions of bundled Hilbert spaces

The bundled version keeps the Hilbert structures of tensor factors
explicit through a sequence of direct sum and tensor constructions.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.HilbertObject

def tripleTensor (E F thirdFactor : HilbertObject) : HilbertObject where
  space := HilbertTensor (HilbertTensor E.space F.space) thirdFactor.space

/-- The elementary tensor in a bundled triple product. -/
def triplePure {E F thirdFactor : HilbertObject} (x : E.space) (y : F.space) (z : thirdFactor.space) :
    (tripleTensor E F thirdFactor).space :=
  HilbertTensor.pure (HilbertTensor.pure x y) z

variable {ι : Type*} (E F thirdFactor : ι → HilbertObject) (T : HilbertObject)
  (p : ∀ i, (E i).space → (F i).space → (thirdFactor i).space → T.space)
  (hg : ∀ i (x x' : (E i).space) (y y' : (F i).space) (z z' : (thirdFactor i).space),
    inner ℂ (p i x y z) (p i x' y' z') = inner ℂ x x' * inner ℂ y y' * inner ℂ z z')
  (ho : ∀ i j, i ≠ j → ∀ (x : (E i).space) (y : (F i).space) (z : (thirdFactor i).space)
    (x' : (E j).space) (y' : (F j).space) (z' : (thirdFactor j).space),
    inner ℂ (p i x y z) (p j x' y' z') = 0)
  (hd : (Submodule.span ℂ (Set.range (fun d : Σ i, ((E i).space × (F i).space) × (thirdFactor i).space =>
    p d.1 d.2.1.1 d.2.1.2 d.2.2))).topologicalClosure = ⊤)

abbrev triple (i : ι) := (tripleTensor (E i) (F i) (thirdFactor i)).space

def orthogonalTriples : lp (triple E F thirdFactor) 2 ≃ₗᵢ[ℂ] T.space :=
  orthogonalHilbertTriples (H := T.space) (fun i => (E i).space) (fun i => (F i).space)
    (fun i => (thirdFactor i).space) p hg ho hd

theorem orthogonalTriples_pure (i : ι) (x : (E i).space) (y : (F i).space) (z : (thirdFactor i).space) :
    orthogonalTriples E F thirdFactor T p hg ho hd
      (lp.single 2 i (triplePure x y z)) = p i x y z :=
  orthogonalHilbertTriples_pure (H := T.space) (fun i => (E i).space) (fun i => (F i).space)
    (fun i => (thirdFactor i).space) p hg ho hd i x y z

end Wormholes.HilbertObject
