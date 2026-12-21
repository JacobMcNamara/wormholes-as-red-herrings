module

public import Wormholes.PinCCollarWithReflections
public import Wormholes.PinCCollarIsoGerm

/-!
# The isomorphism of covers induced by a Pinᶜ collar isomorphism

For an isomorphism covering t ↦ −t use ρ_X followed by an isomorphism
from X̄^∨ preserving t. Changing both signs has no effect on the
underlying cover. The germ of the bundle map determines the induced
isomorphism of covers.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {A B C : CollarWithReflections.{r,l,u,v,m,j,a} V b d}
  {X Y : Collar.{r,l,u,v,m,j,a} V L b}

def underlyingCoverWithNormal (A : CollarWithReflections V b d) := Collar.coverWithNormal d.vec A.collar

def inducedCoverReflection (d : Axis L) (X : Collar V L b) :
    coverWithNormal d.vec X ⟶ coverWithNormal d.vec X.conjugateDual :=
  Collar.rho d.vec d.unit d.rank X ≫ eqToHom (coverWithNormal_conjugateDual d.vec d.unit d.rank X).symm

theorem inducedCoverReflection_cover (d : Axis L) (X : Collar V L b) :
    (OrientedCoverWithNormal.toCover V).map (inducedCoverReflection d X) =
      (OrientedCoverWithNormal.toCover V).map (Collar.rho d.vec d.unit d.rank X) := by
  unfold inducedCoverReflection
  erw [Functor.map_comp, eqToHom_map]
  change _ ≫ (𝟙 (coverWithNormal d.vec X).cover) = _
  erw [Category.comp_id]

theorem inducedCoverReflection_top (d : Axis L) (X : Collar V L b) :
    (inducedCoverReflection d X).germ.top = Cylinder.reflected (rhoOnSliceBundle d.vec d.unit d.rank X) :=
  congrArg DoubleCover.Change.top (inducedCoverReflection_cover d X)

theorem inducedCoverReflection_comp_top (d : Axis L) (p : X.conjugateDual ⟶ Y) :
    (inducedCoverReflection d X ≫ Collar.inducedCoverMap d.vec p).germ.top =
      (CollarIso.ofReflection d p).top := by
  change (inducedCoverReflection d X).germ.top.trans (Collar.inducedCoverMap d.vec p).germ.top = _
  erw [inducedCoverReflection_top, Collar.inducedCoverMap_top, CollarIso.top_ofReflection]
  exact Arrow.mk_eq.mpr fun _ _ => Filter.EventuallyEq.rfl

theorem existsUnique_inducedCoverMap (p : A ⟶ B) :
    ∃! f : underlyingCoverWithNormal A ⟶ underlyingCoverWithNormal B, f.germ.top = CollarIso.top p := by
  have hex : ∃ f : underlyingCoverWithNormal A ⟶ underlyingCoverWithNormal B, f.germ.top = CollarIso.top p := by
    rcases p.normalForm with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · exact ⟨Collar.inducedCoverMap d.vec q,
        (Collar.inducedCoverMap_top d.vec q).trans (CollarIso.top_ofTimePreserving d q).symm⟩
    · exact ⟨inducedCoverReflection d A.collar ≫ Collar.inducedCoverMap d.vec q, inducedCoverReflection_comp_top d q⟩
  obtain ⟨f,hf⟩ := hex
  exact ⟨f,hf,fun g hg => OrientedCoverWithNormal.Change.ext (hg.trans hf.symm)⟩

def inducedCoverMap (p : A ⟶ B) : underlyingCoverWithNormal A ⟶ underlyingCoverWithNormal B :=
  (existsUnique_inducedCoverMap p).choose

theorem inducedCoverMap_top (p : A ⟶ B) : (inducedCoverMap p).germ.top = CollarIso.top p :=
  (existsUnique_inducedCoverMap p).choose_spec.1

theorem inducedCoverMap_ofTimePreserving (d : Axis L) (p : X ⟶ Y) :
    inducedCoverMap ((inclusion d).map p) = Collar.inducedCoverMap d.vec p :=
  OrientedCoverWithNormal.Change.ext ((inducedCoverMap_top ((inclusion d).map p)).trans
    ((CollarIso.top_ofTimePreserving d p).trans (Collar.inducedCoverMap_top d.vec p).symm))

theorem inducedCoverMap_twist (A : CollarWithReflections V b d) :
    inducedCoverMap (twist A) = (underlyingCoverWithNormal A).interchange :=
  (inducedCoverMap_ofTimePreserving d (Collar.twist A.collar)).trans (Collar.inducedCoverMap_twist d.vec A.collar)

private theorem transport_comp {U W Z S T R : Type*} [TopologicalSpace U] [TopologicalSpace W]
    [TopologicalSpace Z] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace R]
    {u : Set U} {w : Set W} {z : Set Z} {s : Set S} {t : Set T} {r : Set R}
    (i : Arrow u s) (j : Arrow w t) (k : Arrow z r) (p : Arrow u w) (q : Arrow w z) :
    i.symm.trans ((p.trans q).trans k) =
      (i.symm.trans (p.trans j)).trans (j.symm.trans (q.trans k)) := by
  simp only [Arrow.assoc, ← Arrow.assoc j j.symm, Arrow.self_trans_symm, Arrow.refl_trans]

theorem top_comp (p : A ⟶ B) (q : B ⟶ C) :
    CollarIso.top (p ≫ q) = (CollarIso.top p).trans (CollarIso.top q) := by
  have hw : CollarIso.zeroSliceGerm (p ≫ q) = p.zeroSliceGerm.trans q.zeroSliceGerm :=
    Arrow.mk_eq.mpr fun _ _ => Filter.EventuallyEq.rfl
  unfold CollarIso.top
  rw [hw]
  exact transport_comp A.collar.zeroChart B.collar.zeroChart C.collar.zeroChart
    p.zeroSliceGerm q.zeroSliceGerm

def toOrientedCover (d : Axis L) : CollarWithReflections.{r,l,u,v,m,j,a} V b d ⥤ OrientedCoverWithNormal V where
  obj := underlyingCoverWithNormal
  map := inducedCoverMap
  map_id A := by
    change inducedCoverMap ((inclusion d).map (𝟙 A.collar)) = _
    rw [inducedCoverMap_ofTimePreserving]
    exact (Collar.toOrientedCover d.vec).map_id A.collar
  map_comp p q := by
    apply OrientedCoverWithNormal.Change.ext
    change (inducedCoverMap (p ≫ q)).germ.top = (inducedCoverMap p).germ.top.trans (inducedCoverMap q).germ.top
    rw [inducedCoverMap_top, inducedCoverMap_top, inducedCoverMap_top, top_comp]
    rfl

theorem inducedCoverMap_injective : Function.Injective (inducedCoverMap (A := A) (B := B)) := by
  intro p q h
  apply CollarIso.top_injective
  rw [← inducedCoverMap_top p, ← inducedCoverMap_top q, h]

instance toOrientedCover_faithful (d : Axis L) :
    (toOrientedCover.{r,l,u,v,m,j,a} (V := V) (b := b) d).Faithful where
  map_injective {A B p q} hpq := inducedCoverMap_injective (A := A) (B := B) (a₁ := p) (a₂ := q) hpq

end Wormholes.PinPlus.PinC.CollarWithReflections
