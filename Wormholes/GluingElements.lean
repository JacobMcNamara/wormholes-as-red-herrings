module

public import Mathlib.CategoryTheory.Elements
public import Wormholes.GermOutward

/-!
# The groupoid of elements of a functor on boundaries

Let F ∶ G → Type be a functor on a groupoid. For the projection
from its groupoid of elements, the isomorphism classes of objects
(B,y) equipped with a specified isomorphism u ∶ A → B are in
bijection with F(A). Send (B,y,u) to F(u⁻¹)y. The inverse sends
x to the class of (A,x,1_A). This is natural in A and requires
no representability assumption on F.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe u v i

variable {Target : Type u} [Groupoid.{v} Target]

open scoped TypeCat

/-- Isomorphism classes with given boundary, acted on by changes of boundary identification. -/
def outgoingClassFunctor {D : Type*} [Groupoid D] (R : D ⥤ Target) : Target ⥤ Type _ where
  obj A := OutgoingIsoClass R A
  map f := ↾(relabelBoundary f)
  map_id A := by ext x; exact relabelBoundary_id x
  map_comp f g := by ext x; exact (relabelBoundary_comp f g x).symm

namespace BoundaryFunctor

variable (F : Target ⥤ Type i) {A B : Target}

/-- Forget the element of F(B), retaining its boundary B. -/
abbrev projection := Functor.Elements.π F

/-- Send the class of (B,y,u) to F(u⁻¹)y. -/
def elementOfClass (A : Target) : OutgoingIsoClass (projection F) A → F.obj A :=
  Quotient.lift (fun p : Representative (projection F) A => F.map (inv p.boundaryIso) p.region.val)
    (by
      rintro p q ⟨f, hf⟩
      change F.map (inv p.boundaryIso) p.region.val = F.map (inv q.boundaryIso) q.region.val
      rw [← f.map_val, ← F.map_comp_apply]
      congr 3
      change inv p.boundaryIso = (projection F).map f ≫ inv q.boundaryIso
      rw [← hf]
      simp)

/-- Identify F(A) with the classes having boundary A by using the identity of A. -/
def outgoingClassEquiv (A : Target) : F.obj A ≃ OutgoingIsoClass (projection F) A where
  toFun x := present (F.elementsMk A x) (𝟙 A)
  invFun := elementOfClass F A
  left_inv x := by
    change F.map (inv (𝟙 A)) x = x
    simp
  right_inv x := by
    obtain ⟨X, c, rfl⟩ := presentation x
    refine present_eq.mpr ⟨Functor.Elements.homMk c ?_, Category.id_comp c⟩
    change F.map c (F.map (inv c) X.val) = X.val
    rw [← F.map_comp_apply, IsIso.inv_hom_id, F.map_id_apply]

theorem outgoingClassEquiv_apply (x : F.obj A) :
    outgoingClassEquiv F A x = present (R := projection F) (F.elementsMk A x) (𝟙 A) := rfl

theorem elementOfClass_present (X : F.Elements) (c : A ⟶ X.obj) :
    (outgoingClassEquiv F A).symm (present X c) = F.map (inv c) X.val := rfl

theorem outgoingClassEquiv_natural (f : A ⟶ B) (x : F.obj A) :
    relabelBoundary f (outgoingClassEquiv F A x) = outgoingClassEquiv F B (F.map f x) := by
  rw [outgoingClassEquiv_apply, relabelBoundary_present, outgoingClassEquiv_apply, present_eq]
  refine ⟨Functor.Elements.homMk f rfl, ?_⟩
  change (inv f ≫ 𝟙 A) ≫ f = 𝟙 B
  simp

/-- The universe lift accounts for the size of the groupoid of elements. -/
def outgoingClassIso : F ⋙ uliftFunctor.{max u v} ≅ outgoingClassFunctor (projection F) :=
  NatIso.ofComponents (fun A => (Equiv.ulift.trans (outgoingClassEquiv F A)).toIso) (by
    intro A B f
    ext x
    exact (outgoingClassEquiv_natural F f x.down).symm)

end BoundaryFunctor

end Wormholes.Spatial.Germ.Outward
