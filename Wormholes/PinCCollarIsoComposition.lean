module

public import Wormholes.PinCCollarIso
public import Wormholes.PinCReflectionOrientationNormal

/-!
# Composition on the original total spaces

Two reflections cancel because the second one is taken with
both labels reversed. After a change of strip coordinates the
second reflection is pulled back by naturality.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarIso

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

variable {d : Axis L} {X Y Z W : Collar.{r,l,u,v,m,j,a} V L b}


theorem reflected_cancel (p : X.conjugateDual ⟶ Y) (x : X.Total) :
    d.reflection Y (p.map (d.reflection X x)) = p.map x := by
  have h : d.reflection X.conjugateDual (d.reflection X x) = x :=
    X.tube.reflect_both_eq_id X.base X.hb d.vec d.unit d.rank X.unitDet X.unitNormal x
  exact (d.natural p (d.reflection X x)).symm.trans (congrArg p.map h)

def trans (f : CollarIso d X Y) (g : CollarIso d Y Z) : CollarIso d X Z where
  map := f.map.trans g.map
  valid := by
    rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;>
      rcases g.normalForm with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · exact Or.inl ⟨p ≫ q,Homeomorph.ext fun _ => rfl⟩
    · exact Or.inr ⟨conjugateDualIso p ≫ q,Homeomorph.ext fun x => congrArg q.map (d.natural p x)⟩
    · exact Or.inr ⟨p ≫ q,Homeomorph.ext fun _ => rfl⟩
    · exact Or.inl ⟨toConjugateDual p ≫ q,Homeomorph.ext fun x =>
        congrArg q.map (reflected_cancel (d := d) p x).symm⟩

def symm (f : CollarIso d X Y) : CollarIso d Y X where
  map := f.map.symm
  valid := by
    rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · exact Or.inl ⟨Groupoid.inv p,Homeomorph.ext fun _ => rfl⟩
    · refine Or.inr ⟨Groupoid.inv (toConjugateDual p),Homeomorph.ext fun y => ?_⟩
      apply (ofReflection d p).map.injective
      rw [Homeomorph.apply_symm_apply]
      change p.map (d.reflection X (p.map.symm (d.reflection Y y))) = y
      apply (d.reflection Y).injective
      exact (reflected_cancel (d := d) p (p.map.symm (d.reflection Y y))).trans
        (p.map.apply_symm_apply _)

theorem ofTimePreserving_ofTimePreserving (p : X ⟶ Y) (q : Y ⟶ Z) :
    (ofTimePreserving d p).trans (ofTimePreserving d q) = ofTimePreserving d (p ≫ q) := ext fun _ => rfl

theorem ofTimePreserving_ofReflection (p : X ⟶ Y) (q : Y.conjugateDual ⟶ Z) :
    (ofTimePreserving d p).trans (ofReflection d q) = ofReflection d (conjugateDualIso p ≫ q) :=
  ext fun x => congrArg q.map (d.natural p x).symm

theorem ofReflection_ofTimePreserving (p : X.conjugateDual ⟶ Y) (q : Y ⟶ Z) :
    (ofReflection d p).trans (ofTimePreserving d q) = ofReflection d (p ≫ q) := ext fun _ => rfl

theorem ofReflection_ofReflection (p : X.conjugateDual ⟶ Y) (q : Y.conjugateDual ⟶ Z) :
    (ofReflection d p).trans (ofReflection d q) = ofTimePreserving d (toConjugateDual p ≫ q) :=
  ext fun x => congrArg q.map (reflected_cancel (d := d) p x)

theorem ofReflection_as_reflection (p : X.conjugateDual ⟶ Y) :
    ofReflection d p = (reflection d X).trans (ofTimePreserving d p) := by
  rw [reflection, ofReflection_ofTimePreserving, Category.id_comp]

end Wormholes.PinPlus.PinC.CollarIso
