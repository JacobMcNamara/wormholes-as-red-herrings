module

public import Wormholes.GermLocal
public import Mathlib.CategoryTheory.Groupoid

/-!
# The groupoid of germs of homeomorphisms along slices

A morphism between (X,S) and (Y,T) is represented by a homeomorphism
of open neighborhoods carrying S onto T. We may shrink those neighborhoods.
This construction keeps just the topology of a germ of spacetime (§3.1).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter CategoryTheory
open scoped Topology

universe u v w r i

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type r}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {S : Set X} {T : Set Y} {U : Set Z} {V : Set W}

def Map.setoid (S : Set X) (T : Set Y) : Setoid (Map S T) :=
  ⟨Map.EquivOn, Map.equivalence⟩

/-- Germs retain the whole ambient neighborhood up to shrinking. -/
def Arrow (S : Set X) (T : Set Y) := Quotient (Map.setoid S T)

namespace Arrow

def mk (f : Map S T) : Arrow S T := Quotient.mk _ f

theorem mk_eq {f g : Map S T} : mk f = mk g ↔ f.EquivOn g :=
  ⟨Quotient.exact, @Quotient.sound _ (Map.setoid S T) f g⟩

theorem exists_map (f : Arrow S T) : ∃ g, mk g = f := Quotient.exists_rep f

def refl (S : Set X) : Arrow S S := mk (Map.refl S)

def symm : Arrow S T → Arrow T S := Quotient.map Map.symm (fun _ _ => Map.symm_congr)

def trans : Arrow S T → Arrow T U → Arrow S U :=
  Quotient.map₂ Map.trans (fun _ _ h _ _ h' => Map.trans_congr h h')

@[simp] theorem mk_symm (f : Map S T) : (mk f).symm = mk f.symm := rfl

@[simp] theorem mk_trans (f : Map S T) (g : Map T U) :
    (mk f).trans (mk g) = mk (f.trans g) := rfl

theorem assoc (f : Arrow S T) (g : Arrow T U) (k : Arrow U V) :
    (f.trans g).trans k = f.trans (g.trans k) := by
  obtain ⟨f,rfl⟩ := f.exists_map
  obtain ⟨g,rfl⟩ := g.exists_map
  obtain ⟨k,rfl⟩ := k.exists_map
  exact mk_eq.mpr (Map.trans_assoc f g k)

@[simp] theorem refl_trans (f : Arrow S T) : (refl S).trans f = f := by
  obtain ⟨f,rfl⟩ := f.exists_map
  exact mk_eq.mpr f.refl_trans

@[simp] theorem trans_refl (f : Arrow S T) : f.trans (refl T) = f := by
  obtain ⟨f,rfl⟩ := f.exists_map
  exact mk_eq.mpr f.trans_refl

@[simp] theorem self_trans_symm (f : Arrow S T) : f.trans f.symm = refl S := by
  obtain ⟨f,rfl⟩ := f.exists_map
  exact mk_eq.mpr f.self_trans_symm

@[simp] theorem symm_trans_self (f : Arrow S T) : f.symm.trans f = refl T := by
  obtain ⟨f,rfl⟩ := f.exists_map
  exact mk_eq.mpr f.symm_trans_self

@[simp] theorem symm_symm (f : Arrow S T) : f.symm.symm = f := by
  obtain ⟨f,rfl⟩ := f.exists_map
  rfl

end Arrow

/-- An ambient topological space with a specified subset, possibly
disconnected or empty. The subset may be the spatial slice or its
inverse image in a cover of spacetime. -/
structure Slice where
  space : Type u
  [topology : TopologicalSpace space]
  slice : Set space

attribute [instance] Slice.topology

instance : Groupoid.{u} (Slice.{u}) where
  Hom A B := Arrow A.slice B.slice
  id A := Arrow.refl A.slice
  comp := Arrow.trans
  id_comp := Arrow.refl_trans
  comp_id := Arrow.trans_refl
  assoc := Arrow.assoc
  inv := Arrow.symm
  inv_comp := Arrow.symm_trans_self
  comp_inv := Arrow.self_trans_symm

end Wormholes.Spatial.Germ
