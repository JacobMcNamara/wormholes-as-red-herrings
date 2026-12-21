module

public import Wormholes.GermRegionCategory
public import Mathlib.CategoryTheory.Iso

/-!
# The empty region

The nowhere-defined representative gives the unique morphism from
an empty region, even if the target ambient space is empty. Conversely
a region mapping into an empty region is itself empty.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open CategoryTheory

universe v u

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B : Region admissibility}

def fromEmpty (A : Region admissibility) (h : A.carrier = ∅) (B : Region admissibility) : A ⟶ B :=
  mk ⟨fun _ => none, fun _ hx => False.elim (Set.notMem_empty _ (h ▸ hx))⟩

theorem initial (A : Region admissibility) (h : A.carrier = ∅) (B : Region admissibility) :
    Nonempty (A ⟶ B) ∧ Subsingleton (A ⟶ B) := by
  refine ⟨⟨fromEmpty A h B⟩,⟨?_⟩⟩
  intro f g
  obtain ⟨p,rfl⟩ := presentation f
  obtain ⟨q,rfl⟩ := presentation g
  exact mk_eq.mpr fun _ hx => False.elim (Set.notMem_empty _ (h ▸ hx))

theorem empty_of_map (f : A ⟶ B) (h : B.carrier = ∅) : A.carrier = ∅ := by
  obtain ⟨p,rfl⟩ := presentation f
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨g,_,hg,_⟩ := p.localMap x hx
  exact Set.notMem_empty (g x) (h ▸ hg)

def emptyIso (A B : Region admissibility) (ha : A.carrier = ∅) (hb : B.carrier = ∅) : A ≅ B where
  hom := fromEmpty A ha B
  inv := fromEmpty B hb A
  hom_inv_id := (initial A ha A).2.elim _ _
  inv_hom_id := (initial B hb B).2.elim _ _

end Wormholes.Spatial.Germ.Region
