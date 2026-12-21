module

public import Wormholes.GermStructureSheaves

/-!
# Maps of open patches and restriction of local sources

On open sets the partial function is represented locally by ordinary
admissible maps. Its values outside the domain are immaterial. For
the local diffeomorphism rule, the pullbacks are precisely those for
changes of coordinates on the manifold site.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}

open TopologicalSpace
universe w
variable {sheaves : StructureSheaves X} {i j k : I}
  {U U' : Opens (X i)} {V V' : Opens (X j)} {W : Opens (X k)}
  {f : X i → Option (X j)} {g : X j → Option (X k)}

def Patch (admissibility : Rule X) {i j : I} (U : Opens (X i)) (V : Opens (X j))
    (f : X i → Option (X j)) : Prop :=
  ∀ x ∈ U, ∃ a : X i → X j, f =ᶠ[𝓝 x] (some ∘ a) ∧ a x ∈ V ∧ admissibility.adm a x

namespace Patch

theorem incl (admissibility : Rule X) (h : U ≤ U') : Patch admissibility U U' some :=
  fun _ hx => ⟨id,EventuallyEq.rfl,h hx,admissibility.identity _⟩

theorem comp (p : Patch admissibility U V f) (q : Patch admissibility V W g) :
    Patch admissibility U W (fun x => (f x).bind g) := by
  intro x hx
  obtain ⟨a,ea,ha,pa⟩ := p x hx
  obtain ⟨b,eb,hb,pb⟩ := q _ ha
  refine ⟨b ∘ a,?_,hb,admissibility.comp pa pb⟩
  filter_upwards [ea,(admissibility.continuous pa).tendsto.eventually eb] with z he hh
  rw [he]
  exact hh

theorem shrink (p : Patch admissibility U V f) (h : U' ≤ U) : Patch admissibility U' V f :=
  fun x hx => p x (h hx)

theorem enlarge (p : Patch admissibility U V f) (h : V ≤ V') : Patch admissibility U V' f := by
  intro x hx
  obtain ⟨a,e,ha,pa⟩ := p x hx
  exact ⟨a,e,h ha,pa⟩

end Patch

/-- The action of changes of coordinates on sections on open sets.
The identity on an open subset acts by the specified sheaf restriction. -/
structure Pullbacks (admissibility : Rule X) (sheaves : StructureSheaves X) where
  pull : ∀ {i j : I} {U : Opens (X i)} {V : Opens (X j)} {f : X i → Option (X j)},
    Patch admissibility U V f → SectionGerm.Sections (sheaves j) V → SectionGerm.Sections (sheaves i) U
  restrict : ∀ {i : I} {U V : Opens (X i)} (h : U ≤ V) (x : SectionGerm.Sections (sheaves i) V),
    pull (Patch.incl admissibility h) x = SectionGerm.res (sheaves i) h x
  congr : ∀ {i j : I} {U : Opens (X i)} {V : Opens (X j)} {f g : X i → Option (X j)}
    (p : Patch admissibility U V f) (q : Patch admissibility U V g), EqOn f g U →
    ∀ x : SectionGerm.Sections (sheaves j) V, pull p x = pull q x
  comp : ∀ {i j k : I} {U : Opens (X i)} {V : Opens (X j)} {W : Opens (X k)}
    {f : X i → Option (X j)} {g : X j → Option (X k)}
    (p : Patch admissibility U V f) (q : Patch admissibility V W g) (x : SectionGerm.Sections (sheaves k) W),
    pull (p.comp q) x = pull p (pull q x)

end Wormholes.Spatial.Germ
