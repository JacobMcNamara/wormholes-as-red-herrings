module

public import Wormholes.SourceCoherentSite

/-!
# Homotopy descent on discrete diagrams

Without proper refinements the matching space is canonically
homeomorphic to the product of the section spaces.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w b
variable {C : Type u} [Category.{v} C] {S : C}

variable (F : Diagram.{u,v,w} Cᵒᵖ) (P : Patches.{u,v,b} S)

theorem Word.rel {i j} {R : Type} (p : Word P.rel R i j) : P.rel i j := by
  induction p with
  | one f => exact f
  | cons f _ _ h => exact P.comp f h

namespace Matching
variable {F P}

def sectionAt (x : Matching F P) (i : P.Index) : F.obj (op (P.part i)) :=
  x.value i (.one trivial)

theorem continuous_section (i : P.Index) :
    Continuous (fun x : Matching F P => x.sectionAt i) :=
  (continuous_eval_const ()).comp
    (projection (F := F) i (TopCat.of Unit) (.one trivial))

end Matching

namespace Patches

def discrete {ι : Type b} (X : ι → C) (f : ∀ i, X i ⟶ S) [∀ i, Mono (f i)] :
    Patches.{u,v,b} S where
  Index := ι
  step _ _ := False
  irrefl _ := id
  trans h := h.elim
  part := X
  leg := f
  sub h := h.elim
  triangle h := h.elim

variable {ι : Type b} {X : ι → C} (f : ∀ i, X i ⟶ S) [∀ i, Mono (f i)]

theorem discrete_flag {R : Type} {i : ι} (p : (discrete X f).Flag R i) :
    p = .one trivial := by
  cases p with
  | one => rfl
  | @cons _ j _ h _ q =>
    cases j with
    | none => exact False.elim h
    | some k => exact False.elim (q.rel (discrete X f))

def fromSections (x : ∀ i, F.obj (op (X i))) : Matching F (discrete X f) where
  value i _ := x i
  continuous _ _ _ _ := continuous_const
  cut _ _ _ q := False.elim (q.rel (discrete X f))
  zero _ _ _ q := False.elim (q.rel (discrete X f))

def sections : Matching F (discrete X f) ≃ₜ (∀ i, F.obj (op (X i))) where
  toFun x := x.sectionAt
  invFun := fromSections F f
  left_inv x := by
    apply Matching.ext
    intro i p
    rw [discrete_flag f p]
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i => Matching.continuous_section i
  continuous_invFun := Matching.continuous_of_family _ fun i _ _ =>
    (continuous_apply i).comp continuous_fst

theorem comparison_sections (x : F.obj (op S)) (i : ι) :
    sections F f (F.comparison (discrete X f) x) i = F.map (f i).op x := rfl

end Patches
end Wormholes.Source.Coherent
