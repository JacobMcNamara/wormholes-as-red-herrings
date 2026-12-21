module

public import Wormholes.SourceIntersectionJoin

import all TauCeti.Topology.Homotopy.HomotopyPullback.Basic

/-!
# Inverse of the overlap comparison

The midpoint is a local section on the intersection, with outward
paths ending at the two restrictions. The splitting varies continuously
for the matching-space topology, including every parameter test.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w b
variable {C : Type u} [Category.{v} C] {S : C}

variable {F : Diagram.{u,v,w} Cᵒᵖ} {J : GrothendieckTopology C}
  {O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}

variable (sq : IsPullback p q (f false) (f true))

namespace Span

open Node


open TauCeti

namespace Split
omit [∀ i, Mono (f i)]

def coordinate (z : Intersection F p q) : ∀ i, F.obj (op (X i))
  | false => z.val.1
  | true => z.val.2.1

def direction : Bool → C(I,I)
  | false => Halves.left
  | true => Halves.right

def branch (z : Intersection F p q) (i : Bool) :
    Path (z.val.2.2 (Halves.left 0)) (F.map (edge p q i).op (coordinate z i)) where
  toFun t := z.val.2.2 (direction i t)
  continuous_toFun := z.val.2.2.continuous.comp (direction i).continuous
  source' := by
    cases i
    · rfl
    · exact congrArg z.val.2.2 Halves.center
  target' := by
    cases i
    · exact (congrArg z.val.2.2 Halves.left_at_one).trans z.property.1
    · exact (congrArg z.val.2.2 Halves.right_at_one).trans z.property.2

theorem branch_continuous (i : Bool) :
    Continuous (fun z : Intersection F p q × I => (branch z.1 i).toContinuousMap z.2) :=
  ((continuous_subtype_val.comp continuous_fst).snd.snd).eval
    ((direction i).continuous.comp continuous_snd)

end Split

open Split

def split : C(Intersection F p q, Data.{u,v,w,b} F sq) where
  toFun z := glue sq (coordinate z) (z.val.2.2 (Halves.left 0)) (branch z)
  continuous_toFun := by
    apply Matching.continuous_of_family
    intro i T r
    have hz : Continuous (fun z : Intersection F p q × T => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    induction i, r using cases_flag sq with
    | v i =>
      cases i with
      | side j =>
        cases j
        · exact hz.fst
        · exact hz.snd.fst
      | both =>
        exact hz.snd.snd.eval
          (continuous_const (y := Halves.left 0))
    | e j t =>
      exact (branch_continuous j).comp
        (continuous_fst.prodMk (t.continuous.comp continuous_snd))

theorem join_split (z : Intersection F p q) :
    join (split.{u,v,w,b} sq z) = z := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (ContinuousMap.ext ?_)))
  intro t
  have h := Halves.recover (branch z false) (branch z true) ⟨z.val.2.2,z.property.1,z.property.2⟩
    (fun _ => rfl) (fun _ => rfl)
  exact (join_path (split.{u,v,w,b} sq z) t).trans (congrArg (fun l => l.toContinuousMap t) h)

def homeomorph (F : Diagram.{u,v,w} Cᵒᵖ) (sq : IsPullback p q (f false) (f true)) :
    Data.{u,v,w,b} F sq ≃ₜ Intersection F p q where
  toFun := join
  invFun := split sq
  left_inv x := join_injective (join_split sq (join x))
  right_inv := join_split sq
  continuous_toFun := join.continuous
  continuous_invFun := (split sq).continuous

end Span
end Wormholes.Source.Coherent
