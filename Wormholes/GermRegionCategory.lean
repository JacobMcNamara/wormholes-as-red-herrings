module

public import Wormholes.GermRegion

/-!
# Maps of compact regions

The quotient identifies maps that agree throughout a neighborhood
of each point. Composition is independent of both representatives.
No extension to the entire ambient manifold is required.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}

instance category (admissibility : Rule X) : Category (Region admissibility) where
  Hom A B := Quotient (Rep.rel A B)
  id A := Quotient.mk _ (Rep.ident A)
  comp := Quotient.map₂ Rep.comp fun _ _ h _ _ k => Rep.comp_congr h k
  id_comp := by
    intro A B f
    induction f using Quotient.inductionOn with
    | _ p => rfl
  comp_id := by
    intro A B f
    induction f using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      intro x _
      exact Eventually.of_forall fun y => by
        change (p.run y).bind some = p.run y
        cases p.run y <;> rfl
  assoc := by
    intro A B C D f g h
    induction f using Quotient.inductionOn with
    | _ p =>
      induction g using Quotient.inductionOn with
      | _ q =>
        induction h using Quotient.inductionOn with
        | _ r =>
          apply Quotient.sound
          intro x _
          exact Eventually.of_forall fun y => by
            change ((p.run y).bind q.run).bind r.run =
              (p.run y).bind fun z => (q.run z).bind r.run
            cases p.run y <;> rfl

def mk (p : Rep A B) : A ⟶ B := Quotient.mk _ p

theorem presentation (f : A ⟶ B) : ∃ p : Rep A B, mk p = f := Quotient.exists_rep f

theorem mk_eq {p q : Rep A B} : mk p = mk q ↔ p.Agree q :=
  ⟨Quotient.exact,@Quotient.sound _ (Rep.rel A B) p q⟩

@[simp] theorem mk_comp (p : Rep A B) (q : Rep B C) :
    mk p ≫ mk q = mk (p.comp q) := rfl

@[simp] theorem mk_ident (A : Region admissibility) : mk (Rep.ident A) = 𝟙 A := rfl

def map (f : X A.index → X B.index) (hf : MapsTo f A.carrier B.carrier)
    (h : ∀ x ∈ A.carrier, ∀ᶠ y in 𝓝 x, admissibility.adm f y) : A ⟶ B :=
  mk (Rep.ofMap f hf h)

end Wormholes.Spatial.Germ.Region
