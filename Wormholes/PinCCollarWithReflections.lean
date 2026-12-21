module

public import Wormholes.PinCCollarIsoComposition

/-!
# The groupoid of Pinᶜ collars allowing reflection

The isomorphisms may preserve t or send t to −t. The inclusion of
the groupoid with the same objects and only the isomorphisms
preserving t is faithful. The reflection represents ρ_A ∶ A → Ā^∨,
and θ_A acts by the deck transformation on the total space.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {A B C D : CollarWithReflections.{r,l,u,v,m,j,a} V b d}


instance collarGroupoidWithReflections : Groupoid (CollarWithReflections.{r,l,u,v,m,j,a} V b d) where
  Hom A B := CollarIso d A.collar B.collar
  id A := CollarIso.ofTimePreserving d (𝟙 A.collar)
  comp := CollarIso.trans
  inv := CollarIso.symm
  id_comp _ := CollarIso.ext fun _ => rfl
  comp_id _ := CollarIso.ext fun _ => rfl
  assoc _ _ _ := CollarIso.ext fun _ => rfl
  comp_inv f := CollarIso.ext fun x => f.map.symm_apply_apply x
  inv_comp f := CollarIso.ext fun y => f.map.apply_symm_apply y

theorem hom_ext {f g : A ⟶ B} (h : ∀ x, f.map x = g.map x) : f = g :=
  CollarIso.ext h

theorem map_id (x : A.collar.Total) : (𝟙 A : A ⟶ A).map x = x := rfl

theorem map_comp (p : A ⟶ B) (q : B ⟶ C) (x : A.collar.Total) :
    (p ≫ q).map x = q.map (p.map x) := rfl

theorem map_inv (p : A ⟶ B) : (Groupoid.inv p).map = p.map.symm := rfl

def inclusion (d : Axis L) :
    Collar.{r,l,u,v,m,j,a} V L b ⥤ CollarWithReflections V b d where
  obj := allowReflections d
  map := CollarIso.ofTimePreserving d
  map_id _ := rfl
  map_comp p q := (CollarIso.ofTimePreserving_ofTimePreserving p q).symm

instance inclusion_faithful (d : Axis L) :
    (inclusion.{r,l,u,v,m,j,a} (V := V) (b := b) d).Faithful where
  map_injective {X Y _ _} h := TimePreservingIso.ext fun x => congrArg
    (fun k : CollarIso d X Y => k.map x) h

def conjugate (A : CollarWithReflections V b d) : CollarWithReflections V b d := ⟨A.collar.withOppositeOrientation⟩

def reversed (A : CollarWithReflections V b d) : CollarWithReflections V b d := ⟨A.collar.withOppositeNormal⟩

theorem conjugate_twice (A : CollarWithReflections V b d) : A.conjugate.conjugate = A :=
  congrArg (allowReflections d) A.collar.withOppositeOrientation_twice

theorem reversed_twice (A : CollarWithReflections V b d) : A.reversed.reversed = A :=
  congrArg (allowReflections d) A.collar.withOppositeNormal_twice

theorem commute (A : CollarWithReflections V b d) : A.conjugate.reversed = A.reversed.conjugate := rfl

def hermitian (A : CollarWithReflections V b d) : A ⟶ A.conjugate.reversed :=
  CollarIso.reflection d A.collar

theorem hermitian_map (x : A.collar.Total) :
    (hermitian A).map x = d.reflection A.collar x := rfl

/-- The twist θ_A, represented here by the deck transformation of the Pinᶜ bundle. -/
def twist (A : CollarWithReflections V b d) : A ⟶ A := CollarIso.ofTimePreserving d (Collar.twist A.collar)

theorem twist_map (x : A.collar.Total) :
    (twist A).map x = (Collar.twist A.collar).map x := rfl

theorem twist_square (A : CollarWithReflections V b d) : twist A ≫ twist A = 𝟙 A := by
  apply hom_ext
  intro x
  exact congrArg (fun p : A.collar ⟶ A.collar => p.map x) (Collar.twist_square A.collar)

end Wormholes.PinPlus.PinC.CollarWithReflections
