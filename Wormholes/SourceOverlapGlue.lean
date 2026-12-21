module

public import Wormholes.SourceOverlapDescent
public import Wormholes.SourceDescentMaps

/-!
# Gluing an indexed family of identifications of 𝓧-structures
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Indexed

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck
open Pseudofunctor.LocallyDiscreteOpToCat

universe u v v' u' w
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {I : Type w} {S : C} {X : I → C} {f : ∀ i, X i ⟶ S}

namespace Overlap
variable {x : ∀ i, F.obj (.mk (op (X i)))} (d : Overlap (F := F) f x)
  {O : C} {i j k : I} (p : O ⟶ X i) (q : O ⟶ X j)

structure Glued where
  globalSection : F.obj (.mk (op S))
  leg : ∀ i, piece (F := F) x i ⟶ (.mk S globalSection : F.CoGrothendieck)
  base : ∀ i, (leg i).base = f i
  agree : d.Agrees leg

namespace Glued
variable {d} (gluedStructure : d.Glued)

abbrev apex : F.CoGrothendieck := .mk S gluedStructure.globalSection

variable {J : GrothendieckTopology C} [F.IsStack J] (hf : Sieve.ofArrows X f ∈ J S)
  [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))]

include hf in
theorem universal (Y : F.CoGrothendieck) (h : S ⟶ Y.base)
    (s : ∀ i, piece (F := F) x i ⟶ Y) (bs : ∀ i, (s i).base = f i ≫ h) (hs : d.Agrees s) :
    ∃! a : gluedStructure.apex ⟶ Y, a.base = h ∧ ∀ i, gluedStructure.leg i ≫ a = s i :=
  descend d.descent hf gluedStructure.leg gluedStructure.base ((d.agrees_iff _).mp gluedStructure.agree) Y h s bs
    ((d.agrees_iff _).mp hs)

include hf in
theorem ext {Y : F.CoGrothendieck} {a b : gluedStructure.apex ⟶ Y} (hb : a.base = b.base)
    (he : ∀ i, gluedStructure.leg i ≫ a = gluedStructure.leg i ≫ b) : a = b := by
  have eq (i : I) : (gluedStructure.leg i ≫ b).base = f i ≫ b.base := by
    change (gluedStructure.leg i).base ≫ b.base = _
    rw [gluedStructure.base]
  have agree : d.Agrees (fun i => gluedStructure.leg i ≫ b) := by
    intro O i j p q h
    rw [← Category.assoc,← Category.assoc,gluedStructure.agree i j p q h]
  exact (gluedStructure.universal hf Y b.base _ eq agree).unique ⟨hb,he⟩ ⟨rfl,fun _ => rfl⟩

end Glued

variable {J : GrothendieckTopology C} [F.IsStack J]

def glue (hf : Sieve.ofArrows X f ∈ J S) : d.Glued := by
  let g := effective d.descent hf
  exact ⟨g.choose,g.choose_spec.choose,g.choose_spec.choose_spec.1,
    (d.agrees_iff _).mpr g.choose_spec.choose_spec.2⟩

end Overlap
end Wormholes.Source.Indexed

