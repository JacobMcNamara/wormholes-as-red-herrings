module

public import Wormholes.OrthogonalHilbertDistribute
public import Wormholes.QFTOnImages

/-!
# The direct sum of tensor products as a bundled Hilbert space

When one factor is itself a tensor product, bundling the Hilbert
structure gives the same distribution unitary with the single-summand
formula for either choice of decidable equality on the inner index.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.HilbertObject

variable {ι κ : Type*} (E : ι → κ → Type*) (F : ι → Type*) {targetSpaces : ι → Type*}
  [∀ i j, NormedAddCommGroup (E i j)] [∀ i j, InnerProductSpace ℂ (E i j)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  [∀ i, NormedAddCommGroup (targetSpaces i)] [∀ i, InnerProductSpace ℂ (targetSpaces i)]
  (T : ∀ i, lp (E i) 2 ≃ₗᵢ[ℂ] targetSpaces i)

def tensorPairSum : HilbertObject where
  space := lp (fun a : ι × κ => HilbertTensor (E a.1 a.2) (F a.1)) 2

def singlePair (i : ι) (j : κ) (x : E i j) (y : F i) : (tensorPairSum E F).space :=
  lp.single 2 (i,j) (HilbertTensor.pure x y)

def distribute : (tensorPairSum E F).space ≃ₗᵢ[ℂ] lp (fun i => HilbertTensor (targetSpaces i) (F i)) 2 :=
  distributeHilbertTensor E F T

theorem distribute_single [DecidableEq κ] (i : ι) (j : κ) (x : E i j) (y : F i) :
    distribute E F T (singlePair E F i j x y) =
      lp.single 2 i (HilbertTensor.pure (T i (lp.single 2 j x)) y) := by
  refine (distributeHilbertTensor_pure E F T i j x y).trans ?_
  exact congrArg (fun v => lp.single (E := fun k => HilbertTensor (targetSpaces k) (F k)) 2 i
    (HilbertTensor.pure (T i v) y)) single_independent

end Wormholes.HilbertObject
