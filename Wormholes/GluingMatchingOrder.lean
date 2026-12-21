module

public import Wormholes.GluingMatching

/-!
# Listing the internal edges of an intrinsic matching

Choose a linear order to orient the internal edges of a downward
matching. Each source index is then either the mate of a target or
one of the two ends of a unique ordered internal edge.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram.Matching

variable (m : Matching hermitianData A B)

def next : Equiv.Perm (A.Index ⊕ B.Index) := m.mate.indexEquiv

theorem next_twice (i : A.Index ⊕ B.Index) : m.next (m.next i) = i :=
  (congrArg (fun f : A.sum (hermitianData.dual B) ⟶ hermitianData.dual (hermitianData.dual (A.sum
    (hermitianData.dual B))) => f.indexEquiv i)
    m.twice).trans (congrArg (fun e => e i) (Decomposition.eta_index hermitianData (A.sum (hermitianData.dual
      B))))

theorem next_ne (i : A.Index ⊕ B.Index) : m.next i ≠ i := m.distinct i

def through (j : B.Index) : A.Index := Classical.choose (m.target j)

theorem next_target (j : B.Index) : m.next (.inr j) = .inl (m.through j) :=
  Classical.choose_spec (m.target j)

theorem next_through (j : B.Index) : m.next (.inl (m.through j)) = .inr j := by
  rw [← m.next_target, m.next_twice]

theorem through_injective : Function.Injective m.through := by
  intro i j h
  exact Sum.inr.inj ((m.next_through i).symm.trans ((congrArg (fun k => m.next (.inl k)) h).trans
    (m.next_through j)))

variable [LinearOrder A.Index]

/-- An internal edge with its endpoints in increasing order. -/
abbrev Edge := {e : A.Index × A.Index // e.1 < e.2 ∧ m.next (.inl e.1) = .inl e.2}

theorem first (e : m.Edge) : m.next (.inl e.val.1) = .inl e.val.2 := e.property.2

theorem second (e : m.Edge) : m.next (.inl e.val.2) = .inl e.val.1 := by
  rw [← m.first e, m.next_twice]

theorem through_ne_first (j : B.Index) (e : m.Edge) : m.through j ≠ e.val.1 := by
  intro h
  have he := m.next_through j
  rw [h,m.first] at he
  contradiction

theorem through_ne_second (j : B.Index) (e : m.Edge) : m.through j ≠ e.val.2 := by
  intro h
  have he := m.next_through j
  rw [h,m.second] at he
  contradiction

theorem first_injective {e f : m.Edge} (h : e.val.1 = f.val.1) : e = f := by
  have he := m.first e
  rw [h,m.first] at he
  exact Subtype.ext (Prod.ext h (Sum.inl.inj he.symm))

theorem second_injective {e f : m.Edge} (h : e.val.2 = f.val.2) : e = f := by
  have he := m.second e
  rw [h,m.second] at he
  exact Subtype.ext (Prod.ext (Sum.inl.inj he.symm) h)

theorem first_ne_second (e f : m.Edge) : e.val.1 ≠ f.val.2 := by
  intro h
  have he := m.first e
  rw [h,m.second] at he
  have hl := e.property.1
  rw [h, ← Sum.inl.inj he] at hl
  exact (not_lt_of_ge f.property.1.le) hl

def position : B.Index ⊕ (m.Edge ⊕ m.Edge) → A.Index
  | .inl j => m.through j
  | .inr (.inl e) => e.val.2
  | .inr (.inr e) => e.val.1

theorem position_injective : Function.Injective m.position := by
  rintro (i | e | e) (j | f | f) h
  · exact congrArg Sum.inl (m.through_injective h)
  · exact (m.through_ne_second i f h).elim
  · exact (m.through_ne_first i f h).elim
  · exact (m.through_ne_second j e h.symm).elim
  · rw [m.second_injective (e := e) (f := f) h]
  · exact (m.first_ne_second f e h.symm).elim
  · exact (m.through_ne_first j e h.symm).elim
  · exact (m.first_ne_second e f h).elim
  · rw [m.first_injective (e := e) (f := f) h]

theorem position_surjective : Function.Surjective m.position := by
  intro i
  cases h : m.next (.inl i) with
  | inr j =>
    have h' := m.next_twice (.inl i)
    rw [h, m.next_target] at h'
    exact ⟨.inl j, Sum.inl.inj h'⟩
  | inl j =>
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact ⟨.inr (.inr ⟨(i,j), hlt, h⟩),rfl⟩
    · exact (m.next_ne _ h).elim
    · have h' := m.next_twice (.inl i)
      rw [h] at h'
      exact ⟨.inr (.inl ⟨(j,i), hlt, h'⟩),rfl⟩

end GluingDiagram.Matching

end Wormholes.Spatial.Germ.Outward
