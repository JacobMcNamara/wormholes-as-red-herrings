module

public import Wormholes.SourceBinaryLift
public import Wormholes.SourceGluedSquare
public import Wormholes.SourceVertical

/-!
# Pushouts in the category of 𝓧-manifolds

Consider an open covering pair on a site, with its intersection square
both a pullback and a pushout. In any stack in groupoids the pushout
of a span of objects of the stack on this diagram exists and lies over the same
union. Only descent for the cover enters the proof.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Binary

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe v u v' u'
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}
  {J : GrothendieckTopology C} [F.IsStack J]
  [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))]
  (sq : IsPullback p q (f false) (f true))
  (hf : Sieve.ofArrows X f ∈ J S)
  (x : ∀ i, F.obj (.mk (op (X i)))) (w : F.obj (.mk (op O)))
  (b : w ⟶ (F.map p.op.toLoc).toFunctor.obj (x false))
  (c : w ⟶ (F.map q.op.toLoc).toFunctor.obj (x true))


def leg {Y : C} {s : F.obj (.mk (op S))} {y : F.obj (.mk (op Y))}
    (r : Y ⟶ S) (l : y ⟶ (F.map r.op.toLoc).toFunctor.obj s) :
    (.mk Y y : F.CoGrothendieck) ⟶ .mk S s := ⟨r,l⟩

omit [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))] in
private theorem over_exists {Y : C} {s : F.obj (.mk (op S))} {y : F.obj (.mk (op Y))}
    (r : Y ⟶ S) (l : (.mk Y y : F.CoGrothendieck) ⟶ .mk S s) (hl : l.base = r) :
    ∃ m : y ⟶ (F.map r.op.toLoc).toFunctor.obj s, leg r m = l := by
  subst r
  exact ⟨l.fiber,rfl⟩

omit [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))] in
private theorem post_iff {Y : C} {s s' : F.obj (.mk (op S))} {y : F.obj (.mk (op Y))}
    (r : Y ⟶ S) (l : y ⟶ (F.map r.op.toLoc).toFunctor.obj s)
    (m : y ⟶ (F.map r.op.toLoc).toFunctor.obj s') (a : s ⟶ s') :
    leg r l ≫ (ι F S).map a = leg r m ↔ l ≫ (F.map r.op.toLoc).toFunctor.map a = m := by
  unfold leg
  erw [homOver_post r y l a]
  exact (homOver_injective (F := F) (X := .mk Y y) (Y := .mk S s') r).eq_iff

include sq hf in
theorem vertical (z : F.obj (.mk (op S)))
    (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z)
    (e : leg p b ≫ leg (f false) (t false) = leg q c ≫ leg (f true) (t true)) :
    VerticalDescent (leg p b) (leg q c) (leg (f false) (t false)) (leg (f true) (t true)) := by
  intro z' l r hl hr h
  obtain ⟨l', rfl⟩ := over_exists (f false) l hl
  obtain ⟨r', rfl⟩ := over_exists (f true) r hr
  let s : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z' :=
    fun i => Bool.rec l' r' i
  obtain ⟨a, ha, hu⟩ := lift_map sq hf x b c t s
    ((square_iff sq x w b c z t).mp e) ((square_iff sq x w b c z' s).mp h)
  refine ⟨a, ⟨(post_iff _ _ l' a).mpr (ha false), (post_iff _ _ r' a).mpr (ha true)⟩, ?_⟩
  rintro a' ⟨al, ar⟩
  apply hu
  rintro (_|_)
  · exact (post_iff _ _ l' a').mp al
  · exact (post_iff _ _ r' a').mp ar

include sq hf in
theorem glued_pushout (po : IsPushout p q (f false) (f true)) :
    ∃ (z : F.obj (.mk (op S))) (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z),
      IsPushout (leg p b) (leg q c) (leg (f false) (t false)) (leg (f true) (t true)) := by
  obtain ⟨z,t,e⟩ := glued_square sq hf x w b c
  exact ⟨z,t,pushout_of_vertical po e (vertical sq hf x w b c z t e)⟩

end Wormholes.Source.Binary
