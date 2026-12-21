module

public import Wormholes.GermCoverReversal

/-!
# Composing Hermitian structures on germs of covers

For ρ_A : A ⟶ Ā^∨, we can compose with ρ_{Ā^∨} or with (ρ_{Ā}^∨)⁻¹.
Cancel double duality and keep Ā̄ as target. In the Pin⁺ examples
these formulas give the identity and θ_A, respectively.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.OrientedCoverWithNormal

open Filter
open scoped Topology

universe u v
open CategoryTheory
variable {V : Type*} [AddCommGroup V] {X Y : OrientedCoverWithNormal.{u,v} V}

abbrev Hermitian (X : OrientedCoverWithNormal.{u,v} V) := X ⟶ X.conjugate.reversed

def reindex (h : X = Y) (f : Hermitian Y) : Hermitian X :=
  eqToHom h ≫ f ≫ eqToHom (congrArg (fun Z => Z.conjugate.reversed) h.symm)

theorem forget_reindex (h : X = Y) (f : Hermitian Y) :
    (toCover V).map (reindex h f) =
      eqToHom (congrArg cover h) ≫ (toCover V).map f ≫ eqToHom (congrArg (fun Z => Z.conjugate.reversed.cover) h.symm) := by
  cases h
  rfl

def comparison (f : Hermitian X)
    (g : X.conjugate.reversed ⟶ X.conjugate.conjugate.reversed.reversed) :
    X ⟶ X.conjugate.conjugate :=
  f ≫ g ≫ eqToHom X.conjugate.conjugate.reversed_twice

theorem forget_comparison (f : Hermitian X)
    (g : X.conjugate.reversed ⟶ X.conjugate.conjugate.reversed.reversed) :
    (toCover V).map (comparison f g) = (toCover V).map f ≫ (toCover V).map g := by
  unfold comparison
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map]
  change _ ≫ (toCover V).map g ≫ (𝟙 X.cover) = _
  erw [Category.comp_id]
  rfl

def doubleConjugation (X : OrientedCoverWithNormal.{u,v} V) : X ⟶ X.conjugate.conjugate :=
  eqToHom X.conjugate_twice.symm

omit [AddCommGroup V] in
theorem forget_doubleConjugation (X : OrientedCoverWithNormal.{u,v} V) :
    (toCover V).map X.doubleConjugation = 𝟙 X.cover := by
  rw [doubleConjugation, eqToHom_map]
  rfl

theorem comparison_top (f : Hermitian X)
    (g : X.conjugate.reversed ⟶ X.conjugate.conjugate.reversed.reversed) :
    (comparison f g).germ.top = f.germ.top.trans g.germ.top :=
  congrArg DoubleCover.Change.top (forget_comparison f g)

omit [AddCommGroup V] in
theorem doubleConjugation_top (X : OrientedCoverWithNormal.{u,v} V) :
    X.doubleConjugation.germ.top = Arrow.refl X.cover.total.slice :=
  congrArg DoubleCover.Change.top (forget_doubleConjugation X)

omit [AddCommGroup V] in
theorem doubleConjugation_ne_deck [Nonempty X.cover.total.slice] :
    X.doubleConjugation ≠ X.interchange ≫ X.doubleConjugation := by
  intro h
  have he := congrArg (fun f : X ⟶ X.conjugate.conjugate => f.germ.top) h
  change X.doubleConjugation.germ.top = X.cover.deck.trans X.doubleConjugation.germ.top at he
  erw [doubleConjugation_top, Arrow.trans_refl] at he
  exact X.cover.deck_ne_refl he.symm

end Wormholes.Spatial.Germ.OrientedCoverWithNormal
