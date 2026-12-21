module

public import Wormholes.SourceDiscreteMatching

/-!
# Descent for the empty and for disjoint covers

Both follow from the same comparison for covering diagrams.
There is no fibrancy or separation requirement on restriction maps.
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

namespace Patches

def empty (S : C) : Patches.{u,v,b} S where
  Index := PEmpty.{b+1}
  step _ _ := False
  irrefl i := i.elim
  trans h := h.elim
  part i := i.elim
  leg i := i.elim
  mono i := i.elim
  sub h := h.elim
  triangle h := h.elim

theorem empty_covers (hs : (⊥ : Sieve S) ∈ J S) : (empty.{u,v,b} S).Covers J where
  cover := J.superset_covering bot_le hs
  overlap {_ i} := PEmpty.elim i

def emptyMap (F : Diagram.{u,v,w} Cᵒᵖ) (S : C) :
    Matching F (empty.{u,v,b} S) ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨fun i => PEmpty.elim i, fun i => PEmpty.elim i, fun i => PEmpty.elim i,
    fun i => PEmpty.elim i⟩
  left_inv _ := Matching.ext fun i => PEmpty.elim i
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def apart (f : ∀ i, X i ⟶ S) [∀ i, Mono (f i)] : Patches.{u,v,b} S :=
  discrete (fun i : ULift.{b} Bool => X i.down) (fun i => f i.down)

omit [∀ i, Mono (f i)] in
theorem of_two (P : Patches.{u,v,b} S)
    (h : Sieve.ofArrows X f ∈ J S)
    (k : ∀ i, (Sieve.ofArrows P.part P.leg) (f i)) :
    Sieve.ofArrows P.part P.leg ∈ J S := by
  apply J.superset_covering _ h
  intro Y g hg
  obtain ⟨i,t,rfl⟩ := Sieve.ofArrows.exists hg
  exact Sieve.downward_closed _ (k i) t

theorem apart_covers (sq : IsPullback p q (f false) (f true))
    (h : Sieve.ofArrows X f ∈ J S) (ho : (⊥ : Sieve O) ∈ J O) :
    (apart.{u,v,b} f).Covers J := by
  let P := apart.{u,v,b} f
  refine ⟨of_two P h (fun i => Sieve.ofArrows_mk P.part P.leg ⟨i⟩),?_⟩
  rintro W ⟨i⟩ ⟨j⟩ g k e
  by_cases a : i = j
  · subst j
    exact P.common_mem J ⟨i⟩ (.inl rfl) (.inl rfl) g rfl
  · have ex : Nonempty (W ⟶ O) := by
      cases i <;> cases j
      · exact (a rfl).elim
      · exact ⟨sq.lift g k e⟩
      · exact ⟨sq.lift k g e.symm⟩
      · exact (a rfl).elim
    obtain ⟨l⟩ := ex
    have hw := J.pullback_stable l ho
    rw [Sieve.pullback_bot] at hw
    exact J.superset_covering bot_le hw

def two (D : Bool → TopCat.{w}) :
    (∀ i : ULift.{b} Bool, D i.down) ≃ₜ (D false × D true) where
  toFun x := (x ⟨false⟩, x ⟨true⟩)
  invFun x i := Bool.rec (motive := fun i => D i) x.1 x.2 i.down
  left_inv x := funext fun i => by rcases i with ⟨_|_⟩ <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply _).prodMk (continuous_apply _)
  continuous_invFun := continuous_pi (by rintro ⟨_|_⟩; exact continuous_fst; exact continuous_snd)

def apartMap (F : Diagram.{u,v,w} Cᵒᵖ) (f : ∀ i, X i ⟶ S) [∀ i, Mono (f i)] :
    Matching F (apart.{u,v,b} f) ≃ₜ (F.obj (op (X false)) × F.obj (op (X true))) :=
  (sections F (fun i : ULift.{b} Bool => f i.down)).trans (two (fun i => F.obj (op (X i))))

end Patches

open Patches

theorem Diagram.IsSheaf.empty (hF : F.IsSheaf.{u,v,w,b} J) (hs : (⊥ : Sieve S) ∈ J S) :
    (ContinuousMap.const (F.obj (op S)) PUnit.unit.{1}).IsWeakHomotopyEquivalence :=
  (emptyMap F S).isWeakHomotopyEquivalence.comp (hF _ (empty_covers hs))

theorem Diagram.IsSheaf.disjoint (hF : F.IsSheaf.{u,v,w,b} J)
    (sq : IsPullback p q (f false) (f true))
    (h : Sieve.ofArrows X f ∈ J S) (ho : (⊥ : Sieve O) ∈ J O) :
    ((F.map (f false).op).prodMk (F.map (f true).op)).IsWeakHomotopyEquivalence :=
  (apartMap F f).isWeakHomotopyEquivalence.comp (hF _ (apart_covers sq h ho))

end Wormholes.Source.Coherent
