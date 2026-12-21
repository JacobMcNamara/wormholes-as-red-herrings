module

public import Wormholes.GermLifts

/-!
# Testing a composite of lifts on the distinguished subset

The argument is independent of any product neighborhood. It applies
to a pair of marked isomorphisms over mutually inverse frame changes.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Arrow

open Filter
open scoped Topology

variable {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace B]
  {S : Set X} {T : Set Y} {D : Set A} {E : Set B}
  {p : Projection D S} {q : Projection E T}
  {f : Arrow D E} {g : Arrow E D} {k : Arrow S T} {l : Arrow T S}

theorem Lifts.eq_iff_onSlice {f' : Arrow D E} (hf : f.Lifts p q k)
    (hg : f'.Lifts p q k) (hi : IsLocallyInjective q.proj) :
    f = f' ↔ f.onSlice = f'.onSlice :=
  ⟨congrArg onSlice, eq_of_locallyInjective q.proj hi (hf.overEq hg)⟩

theorem Lifts.trans_eq_iff {z : Arrow D D} (hf : f.Lifts p q k) (hg : g.Lifts q p l)
    (hi : IsLocallyInjective p.proj) (h : k.trans l = refl S)
    (hz : z.Lifts p p (refl S)) :
    f.trans g = z ↔ f.onSlice.trans g.onSlice = z.onSlice := by
  have he := hf.trans hg
  rw [h] at he
  rw [he.eq_iff_onSlice hz hi, onSlice_trans]

theorem Lifts.trans_eq_refl_iff (hf : f.Lifts p q k) (hg : g.Lifts q p l)
    (hi : IsLocallyInjective p.proj) (h : k.trans l = refl S) :
    f.trans g = refl D ↔ ∀ x, g.onSlice (f.onSlice x) = x := by
  rw [hf.trans_eq_iff hg hi h (lifts_refl p), onSlice_refl]
  exact ⟨fun he x => congrArg (fun j : D ≃ₜ D => j x) he, fun he => Homeomorph.ext (fun x => he x)⟩

/-- Change coordinates by an arbitrary ambient germ, including on the bundle. -/
def transport (e : Arrow D E) (a : Arrow D D) : Arrow E E :=
  (e.symm.trans a).trans e

theorem transport_trans (e : Arrow D E) (a b : Arrow D D) :
    (transport e a).trans (transport e b) = transport e (a.trans b) := by
  simp only [transport, assoc, ← assoc e e.symm, self_trans_symm, refl_trans]

theorem transport_refl (e : Arrow D E) : transport e (refl D) = refl E := by
  rw [transport, trans_refl, symm_trans_self]

theorem transport_injective (e : Arrow D E) : Function.Injective (transport e) := by
  have hh (a : Arrow D D) : transport e.symm (transport e a) = a := by
    rw [transport, transport, symm_symm, ← assoc e, ← assoc e, self_trans_symm, refl_trans,
      assoc, self_trans_symm, trans_refl]
  exact Function.LeftInverse.injective (f := transport e) (g := transport e.symm) hh

theorem Lifts.transport {a : Arrow D D} {b : Arrow S S} (hf : f.Lifts p q k)
    (ha : a.Lifts p p b) :
    (Arrow.transport f a).Lifts q q (Arrow.transport k b) :=
  (hf.symm.trans ha).trans hf

end Wormholes.Spatial.Germ.Arrow
