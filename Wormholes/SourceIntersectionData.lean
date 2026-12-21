module

public import Wormholes.SourceIntersectionFlags

/-!
# Local sections and their paths to the intersection

Compute the homotopy coherent matching object for a pullback
cover. Both arms start at the same section on the overlap.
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


abbrev Data (F : Diagram.{u,v,w} Cᵒᵖ) (sq : IsPullback p q (f false) (f true)) :=
  Matching F (patches.{u,v,b} sq)

variable {sq}

def path (x : Data.{u,v,w,b} F sq) (i : Bool) :
    Path (X := F.obj (op O)) (x.sectionAt both) (F.map (edge p q i).op (x.sectionAt (side i))) where
  toFun t := x.value both (arm sq i t)
  continuous_toFun := x.continuous both (arm sq i (ContinuousMap.id I))
  source' := x.zero _ _ (vertex sq (side i)) (overlapInclusion sq i)
  target' := x.cut _ _ (vertex sq (side i)) (overlapInclusion sq i)

theorem path_continuous (i : Bool) :
    Continuous (fun z : Data.{u,v,w,b} F sq × I => (path z.1 i).toContinuousMap z.2) := by
  have h := Matching.projection (F := F) (P := patches.{u,v,b} sq) both (TopCat.of I)
    (arm sq i (ContinuousMap.id I))
  exact (h.comp continuous_fst).eval continuous_snd

variable (sq)
  (a : ∀ i : Bool, F.obj (op (X i))) (m : F.obj (op O))
  (l : ∀ i, Path m (F.map (edge p q i).op (a i)))

def atNode : ∀ i : Node.{b}, F.obj (op (part X O i))
  | side i => a i
  | both => m

def evaluate (i : Node.{b}) (r : (patches.{u,v,b} sq).Flag I i) :
    F.obj (op (part X O i)) :=
  cases_flag sq (M := fun i _ => F.obj (op (part X O i))) (atNode a m) (fun j t => l j t) i r

def glue : Data.{u,v,w,b} F sq where
  value := evaluate sq a m l
  continuous i T _ p' := by
    induction i, p' using cases_flag sq with
    | v i => exact continuous_const (y := atNode a m i)
    | e j t => exact (l j).continuous.comp t.continuous
  cut i j r s := by
    revert r
    induction i, j, s using cases_tail sq with
    | m i =>
      intro r
      rw [only_vertex sq i r]
      exact (l i).target
  zero i j r s := by
    revert r
    induction i, j, s using cases_tail sq with
    | m i =>
      intro r
      rw [only_vertex sq i r]
      exact (l i).source

end Span
end Wormholes.Source.Coherent
