module

public import Wormholes.GermPatchAgree

/-!
# Pullback of 𝓧-structures along a germ

Represent an 𝓧-structure on a target neighborhood and restrict the source
as needed. The computation formula uses any such choice, permitting
nested neighborhoods for a composite.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Pullbacks

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}

open TopologicalSpace
universe w
variable {sheaves : StructureSheaves X} (pullbacks : Pullbacks admissibility sheaves)

open SectionGerm

def onRep (p : Region.Rep A B) (s : Rep (sheaves B.index) B.carrier) :
    Rep (sheaves A.index) A.carrier :=
  pullbacks.atPatch p s (p.exists_patch s.domain s.contains).choose_spec.1
    (p.exists_patch s.domain s.contains).choose_spec.2

def onGerm : (A ⟶ B) → sheaves.At B → sheaves.At A :=
  Quotient.map₂ (pullbacks.onRep (A := A) (B := B)) fun _ _ hp _ _ hs =>
    pullbacks.agree hp hs _ _ _ _

theorem onGerm_at (p : Region.Rep A B) (s : Rep (sheaves B.index) B.carrier)
    {U : Opens (X A.index)} (h : A.carrier ⊆ U) (hp : Patch admissibility U s.domain p.run) :
    pullbacks.onGerm (Region.mk p) (SectionGerm.mk s) = SectionGerm.mk (pullbacks.atPatch p s h hp) :=
  SectionGerm.mk_eq.mpr (pullbacks.agree (p := p) (q := p) (fun _ _ => EventuallyEq.rfl)
    (.refl s) _ h _ hp)

theorem onGerm_comp (f : A ⟶ B) (g : B ⟶ C) (x : sheaves.At C) :
    pullbacks.onGerm (f ≫ g) x = pullbacks.onGerm f (pullbacks.onGerm g x) := by
  obtain ⟨p,rfl⟩ := Region.presentation f
  obtain ⟨q,rfl⟩ := Region.presentation g
  obtain ⟨s,rfl⟩ := SectionGerm.exists_rep (F := sheaves C.index) (S := C.carrier) x
  obtain ⟨V,hV,hq⟩ := q.exists_patch s.domain s.contains
  obtain ⟨U,hU,hp⟩ := p.exists_patch V hV
  erw [Region.mk_comp, pullbacks.onGerm_at (p.comp q) s hU (hp.comp hq), pullbacks.onGerm_at q s hV hq,
    pullbacks.onGerm_at p (pullbacks.atPatch q s hV hq) hU hp]
  exact congrArg (fun a => SectionGerm.mk (F := sheaves A.index) (S := A.carrier) ⟨U,hU,a⟩)
    (pullbacks.comp hp hq s.value)

theorem onGerm_incl {i : I} {s t : Set (X i)} {hs : IsCompact s} {ht : IsCompact t}
    (h : s ⊆ t) (x : SectionGerm (sheaves i) t) :
    pullbacks.onGerm (Region.incl (hs := hs) (ht := ht) h) x = x.restrict h := by
  obtain ⟨y,rfl⟩ := x.exists_rep
  let p : Region.Rep (Region.piece admissibility s hs) (Region.piece admissibility t ht) :=
    Region.Rep.ofMap id (fun _ hx => h hx) fun _ _ => Eventually.of_forall admissibility.identity
  refine (pullbacks.onGerm_at p y (h.trans y.contains) (Patch.incl admissibility le_rfl)).trans ?_
  exact congrArg (fun a => SectionGerm.mk (F := sheaves i) (S := s) ⟨y.domain,h.trans y.contains,a⟩)
    ((pullbacks.restrict le_rfl y.value).trans (SectionGerm.res_self _))

def action : Action admissibility sheaves where
  pull := pullbacks.onGerm
  identity A x := (pullbacks.onGerm_incl (hs := A.compact) (ht := A.compact)
    (Subset.refl A.carrier) x).trans (SectionGerm.restrict_self _)
  comp := pullbacks.onGerm_comp
  restrict := pullbacks.onGerm_incl

end Wormholes.Spatial.Germ.Pullbacks
