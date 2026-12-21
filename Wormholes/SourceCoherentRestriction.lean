module

public import Wormholes.SourceCoherentSquare

/-!
# Restriction to the data needed by the fundamental groupoid

The cubical functor supplies the two-dimensional homotopies and
their endpoint coherences. The resulting groupoids are not asserted
to be a stack.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w
variable {C : Type u} [Category.{v} C] {A B D E : C}

namespace Diagram
variable (F : Diagram.{u,v,w} C)

def cube (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (x : F.obj A) : C(I × I,F.obj E) where
  toFun z := F.run (.cons f z.1 (.cons g z.2 (.one h))) x
  continuous_toFun :=
    (F.continuous (.cons f (ContinuousMap.fst (α := I) (β := I))
      (.cons g ContinuousMap.snd (.one h)))).comp (continuous_id.prodMk (continuous_const (y := x)))

/-- Forget only the unused higher-dimensional operations. -/
def restrict : SpaceDiagram.{u,v,w} C where
  obj := F.obj
  map := F.map
  unit := F.identity
  comp := F.pair
  left f x := by
    apply constant_paths _ _ (F.map f x) _ (fun _ => rfl)
    intro t
    rw [Path.trans_apply]
    split_ifs
    · exact F.left (.one f) _ _
    · rfl
  right f x := by
    apply constant_paths _ _ (F.map f x) _ (fun _ => rfl)
    intro t
    rw [Path.trans_apply]
    split_ifs
    · exact F.right (.one f) _ _
    · rfl
  triple f g h x := by
    apply square (F.cube f g h x)
    · intro t
      exact F.zero (.one f) (.cons g t (.one h)) x
    · intro t
      exact F.cut (.cons f t (.one g)) (.one h) x
    · intro t
      exact F.zero (.cons f t (.one g)) (.one h) x
    · intro t
      exact F.cut (.one f) (.cons g t (.one h)) x

end Diagram
end Wormholes.Source.Coherent
