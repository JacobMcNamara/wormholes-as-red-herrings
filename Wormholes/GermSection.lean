module

public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Germs of sections along subsets

A representative consists of a section of the sheaf on an open
neighborhood of the subset. Two representatives are identified if
they restrict to the same section on some smaller neighborhood.
Restriction along an inclusion of subsets retains the representative.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open TopologicalSpace CategoryTheory Opposite

universe u v

variable {X : TopCat.{u}} {F : TopCat.Sheaf (Type v) X} {S T K : Set X}

namespace SectionGerm

abbrev Sections (F : TopCat.Sheaf (Type v) X) (U : Opens X) := F.1.obj (op U)

variable {U V W : Opens X}

def res (F : TopCat.Sheaf (Type v) X) (h : U ≤ V) (x : Sections F V) : Sections F U :=
  F.1.map (homOfLE h).op x

theorem res_self (x : Sections F U) : res F le_rfl x = x := by
  change F.1.map (𝟙 _) x = x
  rw [F.1.map_id]
  rfl

theorem res_res (i : U ≤ V) (j : V ≤ W) (x : Sections F W) :
    res F i (res F j x) = res F (i.trans j) x := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← F.1.map_comp]
  rfl

structure Rep (F : TopCat.Sheaf (Type v) X) (S : Set X) where
  domain : Opens X
  contains : S ⊆ domain
  value : Sections F domain

namespace Rep

def restrict (x : Rep F S) (h : T ⊆ S) : Rep F T :=
  ⟨x.domain,h.trans x.contains,x.value⟩

def Same (x y : Rep F S) : Prop :=
  ∃ W : Opens X, S ⊆ W ∧ ∃ (i : W ≤ x.domain) (j : W ≤ y.domain),
    res F i x.value = res F j y.value

theorem agree_smaller {x : Sections F U} {y : Sections F V}
    {i : W ≤ U} {j : W ≤ V} (he : res F i x = res F j y)
    {W' : Opens X} (k : W' ≤ W) :
    res F (k.trans i) x = res F (k.trans j) y := by
  rw [← res_res k i, ← res_res k j, he]

theorem Same.refl (x : Rep F S) : x.Same x :=
  ⟨x.domain,x.contains,le_rfl,le_rfl,rfl⟩

theorem Same.symm {x y : Rep F S} (h : x.Same y) : y.Same x := by
  obtain ⟨W,hW,i,j,he⟩ := h
  exact ⟨W,hW,j,i,he.symm⟩

theorem Same.trans {x y z : Rep F S} (h : x.Same y) (h' : y.Same z) : x.Same z := by
  obtain ⟨U,hU,i,j,he⟩ := h
  obtain ⟨V,hV,k,l,he'⟩ := h'
  exact ⟨U ⊓ V, fun _ hx => ⟨hU hx,hV hx⟩, inf_le_left.trans i, inf_le_right.trans l,
    (agree_smaller he (inf_le_left (b := V))).trans (agree_smaller he' inf_le_right)⟩

theorem Same.restrict {x y : Rep F S} (he : x.Same y) (h : T ⊆ S) :
    (x.restrict h).Same (y.restrict h) := by
  obtain ⟨W,hW,i,j,e⟩ := he
  exact ⟨W,h.trans hW,i,j,e⟩

def sameSetoid (F : TopCat.Sheaf (Type v) X) (S : Set X) : Setoid (Rep F S) where
  r := Same
  iseqv := ⟨Same.refl, Same.symm, Same.trans⟩

end Rep

end SectionGerm

def SectionGerm (F : TopCat.Sheaf (Type v) X) (S : Set X) :=
  Quotient (SectionGerm.Rep.sameSetoid F S)

namespace SectionGerm

def mk (x : Rep F S) : SectionGerm F S := Quotient.mk _ x

theorem mk_eq {x y : Rep F S} : mk x = mk y ↔ x.Same y :=
  ⟨Quotient.exact, @Quotient.sound _ (Rep.sameSetoid F S) x y⟩

theorem exists_rep (f : SectionGerm F S) : ∃ x, mk x = f := Quotient.exists_rep f

def restrict (f : SectionGerm F S) (h : T ⊆ S) : SectionGerm F T :=
  Quotient.map (fun x => x.restrict h) (fun _ _ he => Rep.Same.restrict he h) f

theorem restrict_mk (x : Rep F S) (h : T ⊆ S) :
    (mk x).restrict h = mk (x.restrict h) := rfl

theorem restrict_self (f : SectionGerm F S) : f.restrict (Set.Subset.refl S) = f := by
  obtain ⟨x,rfl⟩ := f.exists_rep
  rfl

theorem restrict_restrict (f : SectionGerm F S) (h : T ⊆ S) (k : K ⊆ T) :
    (f.restrict h).restrict k = f.restrict (k.trans h) := by
  obtain ⟨x,rfl⟩ := f.exists_rep
  rfl

end SectionGerm

end Wormholes.Spatial.Germ
