module

public import Wormholes.SourceHigherSheaf
public import Wormholes.SourceRelativeDescent
public import Wormholes.SourceGermAgree

/-!
# What it means to preserve an 𝓧-structure (§3.1)

For 𝓧-manifolds M and N, an arrow M ⟶ N consists of a smooth local
diffeomorphism f and a path class [p] from the structure on M to the
pullback along f of the structure on N. `exists_structurePath` gives
a representative, and `xLocalDiffeomorph_eq_iff` tests equality over f.
Such an arrow need not be invertible. `xIsoOver` treats diffeomorphisms.

For germs, compare both f and [p] after restriction to a common smaller
neighborhood. For gluing, keep [p] on the overlap when taking components
of the space of structures. This is why `gluingClasses` uses triples.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HigherSheaf

open CategoryTheory Opposite
open Wormholes.Spatial.Germ
open Coherent
open scoped Topology


universe u v h r
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

universe w
open TopologicalSpace SmoothStack SmoothStack.GermRep
variable (X : HigherSheaf.{u,v,h,r} smoothModel)


variable {M N : X.pathGroupoids.XManifold}

/-- A path representing an identification of 𝓧-structures over f. -/
abbrev StructurePath (f : M.base ⟶ N.base) :=
  Path (X.structuresEquiv M.base M.fiber) (X.pull f (X.structuresEquiv N.base N.fiber))

/-- The 𝓧-preserving local diffeomorphism (f,[p]). -/
def xLocalDiffeomorph (f : M.base ⟶ N.base) (p : X.StructurePath (M := M) (N := N) f) : M ⟶ N :=
  ⟨f,PathDescent.arrow p⟩

theorem xLocalDiffeomorph_eq_iff (f : M.base ⟶ N.base)
    (p q : X.StructurePath (M := M) (N := N) f) :
    X.xLocalDiffeomorph (M := M) (N := N) f p = X.xLocalDiffeomorph f q ↔ Path.Homotopic p q := by
  rw [← FundamentalGroupoid.fromPath_eq_iff_homotopic]
  constructor
  · intro e
    have h := Pseudofunctor.CoGrothendieck.Hom.congr e
    change PathDescent.arrow p = PathDescent.arrow q ≫ 𝟙 _ at h
    exact h.trans (Category.comp_id _)
  · exact fun e => congrArg (fun a => (⟨f,a⟩ : M ⟶ N)) e

theorem exists_structurePath (a : M ⟶ N) :
    ∃ p : X.StructurePath (M := M) (N := N) a.base,
      X.xLocalDiffeomorph (M := M) (N := N) a.base p = a := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.fiber
  exact ⟨p,congrArg (fun b => (⟨a.base,b⟩ : M ⟶ N)) hp⟩

/-- Both paths are taken over the same local diffeomorphism. -/
def SameXLocalDiffeomorph (a b : M ⟶ N) : Prop :=
  ∃ (f : M.base ⟶ N.base) (p q : X.StructurePath (M := M) (N := N) f),
    X.xLocalDiffeomorph f p = a ∧ X.xLocalDiffeomorph f q = b ∧ Path.Homotopic p q

theorem sameXLocalDiffeomorph_iff (a b : M ⟶ N) : X.SameXLocalDiffeomorph a b ↔ a = b := by
  constructor
  · rintro ⟨f,p,q,rfl,rfl,h⟩
    exact (X.xLocalDiffeomorph_eq_iff _ _ _).mpr h
  · rintro rfl
    obtain ⟨p,hp⟩ := X.exists_structurePath a
    exact ⟨_,p,p,hp,hp,Path.Homotopic.refl _⟩

theorem germ_eq_iff {Y : X.pathGroupoids.GermRep} {K : Set M.base.space}
    (a b : Chart M K Y) :
    a.germ = b.germ ↔ ∃ (W : Opens M.base.space) (_ : K ⊆ W)
      (i : W ≤ a.dom) (j : W ≤ b.dom),
      X.SameXLocalDiffeomorph (withinOpen M i ≫ a.app) (withinOpen M j ≫ b.app) := by
  simp only [X.sameXLocalDiffeomorph_iff,a.germ_eq_iff b]

section
open PathDescent TauCeti
variable {S O : Spacetime.{u} smoothModel} {L : Bool → Spacetime.{u} smoothModel} {f : ∀ i, L i ⟶ S}
  [∀ i, Mono (f i)] {p : O ⟶ L false} {q : O ⟶ L true}

/-- The transition on the intersection survives in the quotient.
The inverse constructs the global class supplied by descent. -/
def gluingClasses (sq : IsPullback p q (f false) (f true))
    (h : Sieve.ofArrows L f ∈ Spacetime.site smoothModel S) :
    ZerothHomotopy (X.Structures S) ≃ Quotient (GluingDatum.relation (X.pull p) (X.pull q)) :=
  gluedClasses (X.presheaf.restrict.transition sq) (Diagram.IsSheaf.binary sq X.descent h)

theorem gluingClasses_mk (sq : IsPullback p q (f false) (f true))
    (h : Sieve.ofArrows L f ∈ Spacetime.site smoothModel S) (x : X.Structures S) :
    X.gluingClasses sq h (.mk x) = Quotient.mk (GluingDatum.relation (X.pull p) (X.pull q))
      ⟨X.pull (f false) x,X.pull (f true) x,
        arrow ((X.presheaf.restrict.transition sq).evalAt x)⟩ :=
  gluedClasses_mk _ (Diagram.IsSheaf.binary sq X.descent h) x

end
end Wormholes.Source.HigherSheaf
