module

public import Wormholes.PinCSliceFunctor

/-!
# Conjugation on the central slice

Reversing the orientation label leaves the underlying principal bundle
unchanged. The resulting identification commutes with the identification
for the reversed coorientation, including the commutation transport.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open CategoryTheory Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

def sliceBar (d : Axis L) :
    bar d ⋙ sliceFunctor.{r,l,u,v,m,j,a} (V := V) (b := b) d ≅
      sliceFunctor d ⋙ CategoryTheory.Equivalence.refl.functor :=
  NatIso.ofComponents (fun A => Iso.refl (TopCat.of A.collar.SliceSpace)) (fun _ => rfl)

variable {d : Axis L} (A : CollarWithReflections.{r,l,u,v,m,j,a} V b d)

theorem sliceBar_apply (x : A.collar.SliceSpace) : (sliceBar d).hom.app A x = x := rfl

theorem sliceBar_flip :
    (sliceFunctor d).map (eqToHom (Functor.congr_obj (hermitianLaws d).comm A).symm) ≫
        (sliceInterface d).underlyingIso.hom.app ((bar d).obj A) ≫ (sliceBar d).hom.app A =
      (sliceBar d).hom.app ((reverseArrowOfTime d).obj A) ≫
        CategoryTheory.Equivalence.refl.functor.map ((sliceInterface d).underlyingIso.hom.app A) := by
  apply TopCat.ext
  intro x
  exact congrArg Prod.snd (product_center (X := A.collar) x)

end Wormholes.PinPlus.PinC.CollarWithReflections
