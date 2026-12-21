module

public import Wormholes.SourceIntersectionSplit
public import Wormholes.SourceSpaceExcision

import all TauCeti.Topology.Homotopy.HomotopyPullback.Basic

/-!
# From full coherent sheaves to excision

A global 𝓧-structure gives the two indicated composition homotopies on
the overlap. Their concatenation is precisely the transition in the
homotopy pullback. The disjoint and empty comparisons use discrete
diagrams. Thus excision is a theorem of coherent sheaf descent.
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

open TauCeti

theorem Span.comparison (F : Diagram.{u,v,w} Cᵒᵖ) :
    (Span.join.{u,v,w,b} (F := F) (sq := sq)).comp
      (F.comparison (Span.patches sq)) =
    HomotopyPullback.lift (F.restrict.map (f false).op) (F.restrict.map (f true).op)
      (F.restrict.transition sq) := by
  rfl

namespace Diagram.IsSheaf

theorem binary (h : F.IsSheaf.{u,v,w,b} J) (hf : Sieve.ofArrows X f ∈ J S) :
    (HomotopyPullback.lift (F.restrict.map (f false).op) (F.restrict.map (f true).op)
      (F.restrict.transition sq)).IsWeakHomotopyEquivalence := by
  rw [← Span.comparison.{u,v,w,b} sq F]
  exact (Span.homeomorph F sq).isWeakHomotopyEquivalence.comp (h _ (Span.covers sq hf))

theorem excision (h : F.IsSheaf.{u,v,w,b} J) : F.restrict.Excision J where
  empty := h.empty
  binary sq := h.binary sq
  disjoint sq := h.disjoint sq

theorem fullDescent (h : F.IsSheaf.{u,v,w,b} J) : FullDescent F.restrict.value J :=
  h.excision.fullDescent

end Diagram.IsSheaf
end Wormholes.Source.Coherent
