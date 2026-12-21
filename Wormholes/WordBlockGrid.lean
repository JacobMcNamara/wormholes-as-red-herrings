module

public import Wormholes.WordBlockSwap

/-!
# The graded block permutation in the coordinates of three tensor powers
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical

namespace Wormholes

theorem blockSwap_reindex (e : ℂ) (d a b m : ℕ) :
    (((e ^ (a*b) • matrixHeadSwap (PowerBasisIndex d a) (PowerBasisIndex d b) (PowerBasisIndex d m)).submatrix
        (Equiv.prodCongr (Equiv.refl (PowerBasisIndex d b)) (wordAppend d a m).symm)
        (Equiv.prodCongr (Equiv.refl (PowerBasisIndex d a)) (wordAppend d b m).symm)).submatrix
          (wordAppend d b (m+a)).symm (wordAppend d a (m+b)).symm) =
      blockSwap e d a b m := by
  ext z c
  obtain ⟨⟨y,t⟩,rfl⟩ := (wordAppend d b (m+a)).surjective z
  obtain ⟨⟨u,x⟩,rfl⟩ := (wordAppend d a m).surjective t
  obtain ⟨⟨p,t⟩,rfl⟩ := (wordAppend d a (m+b)).surjective c
  obtain ⟨⟨q,r⟩,rfl⟩ := (wordAppend d b m).surjective t
  simp [blockSwap_apply, matrixHeadSwap, headSwapEquiv, Matrix.one_apply,
    and_left_comm]

end Wormholes
