module

public import WStar.HilbertPresheafPresentation
public import WStar.CauchyEquivalence

/-!
# W*-Cauchy completeness of represented categories of Hilbert presheaves

The equivalence transports orthogonal sums and projection splittings.
The W*-structure uses the original pointwise dagger and uniform norm.
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert

open scoped Presheaf

universe t u w v

variable {C : Type u} [Category.{w} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [∀ X Y : C, Norm (X ⟶ Y)]

/-- The analytic and completeness assertions, with the size of sums explicit. -/
structure Presheaf.Complete (preduals : Presentation C) : Prop where
  cStar : CStarCategory (Presheaf.{v} preduals)
  wStar : let := cStar; WStarCategory (Presheaf.{v} preduals)
  complete : IsCauchyComplete.{t} (Presheaf.{v} preduals)

variable [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C]
  {preduals : Presentation C} {P : Pairing.{max v w} C}

theorem Representation.complete (A : Representation preduals P) (d : P.DetectsNorm)
    (h : IsCauchyComplete.{t} C) : Presheaf.Complete.{t,_,_,max v w} preduals where
  cStar := A.cStar d
  wStar := Representation.category.{u,w,v} A d
  complete := h.of_unitary_equivalence A.equivalence A.counit_unitary

end WStar.Hilbert
