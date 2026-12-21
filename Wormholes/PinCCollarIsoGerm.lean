module

public import Wormholes.PinCCollarIso
public import Wormholes.PinCCylinderReflectionGerms
public import Wormholes.GermCylinderTimeSign

/-!
# The ambient germ of a signed change

A change sends the slice at time zero onto the slice at time zero. Conjugating
its germ by the two product charts recovers the spatial identification
and the sign of time on a nonempty cylinder. On the empty source the
bundle map is already unique, so the same construction is faithful.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarIso

open CategoryTheory Wormholes.Spatial.Germ Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {X Y : Collar.{r,l,u,v,m,j,a} V L b}

theorem map_zeroSlice (f : CollarIso d X Y) (x : X.Total) : f.map x ∈ Y.zeroSlice ↔ x ∈ X.zeroSlice := by
  rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · change (p.map x).proj.1.val = 0 ↔ x.proj.1.val = 0
    rw [baseMap_total_proj]
  · change (p.map (d.reflection X x)).proj.1.val = 0 ↔ x.proj.1.val = 0
    rw [baseMap_total_proj p (d.reflection X x)]
    exact X.tube.reflect_zeroSlice X.base X.hb d.vec d.unit d.rank X.unitDet X.unitNormal x

def zeroSliceMap (f : CollarIso d X Y) : Map X.zeroSlice Y.zeroSlice where
  partialHomeomorph := f.map.toOpenPartialHomeomorph
  source := Set.subset_univ _
  target := Set.subset_univ _
  maps x hx := (f.map_zeroSlice x).mpr hx
  back y hy := (f.map_zeroSlice (f.map.symm y)).mp (by rw [Homeomorph.apply_symm_apply]; exact hy)

def zeroSliceGerm (f : CollarIso d X Y) : Arrow X.zeroSlice Y.zeroSlice := Arrow.mk f.zeroSliceMap

theorem zeroSliceGerm_ofTimePreserving (d : Axis L) (p : X ⟶ Y) :
    (ofTimePreserving d p).zeroSliceGerm = Collar.zeroSliceGerm p := rfl

theorem zeroSliceGerm_ofReflection (d : Axis L) (p : X.conjugateDual ⟶ Y) :
    (ofReflection d p).zeroSliceGerm =
      (zeroSliceReflection d.vec d.unit d.rank X).trans (Collar.zeroSliceGerm (X := X.conjugateDual) p) :=
  Arrow.mk_eq.mpr fun _ _ => Filter.EventuallyEq.rfl

def top (f : CollarIso d X Y) :
    Arrow (Cylinder.zero X.SliceSpace) (Cylinder.zero Y.SliceSpace) :=
  X.zeroChart.symm.trans (f.zeroSliceGerm.trans Y.zeroChart)

theorem top_ofTimePreserving (d : Axis L) (p : X ⟶ Y) :
    top (ofTimePreserving d p) = Cylinder.vertical (restriction p) := by
  erw [top, zeroSliceGerm_ofTimePreserving, zeroSliceGerm_zeroChart p, ← Arrow.assoc,
    Arrow.symm_trans_self, Arrow.refl_trans, Cylinder.translationProd_zero]

private theorem reverse_transport {A B S T : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace S] [TopologicalSpace T] {U : Set A} {W : Set B}
    (α : Arrow U (Cylinder.level 0 S)) (β : Arrow W (Cylinder.level 0 T))
    (m : Arrow U U) (q : Arrow U W) (j : S ≃ₜ S) (k : S ≃ₜ T)
    (hm : m.trans α = α.trans (Cylinder.reflectionProd 0 0 j))
    (hq : q.trans β = α.trans (Cylinder.translationProd 0 0 k)) :
    α.symm.trans ((m.trans q).trans β) = Cylinder.reflectionProd 0 0 (j.trans k) := by
  rw [Arrow.assoc m, hq, ← Arrow.assoc m, hm, Arrow.assoc α,
    Cylinder.reflectionProd_trans_translationProd, ← Arrow.assoc, Arrow.symm_trans_self, Arrow.refl_trans]

theorem top_ofReflection (d : Axis L) (p : X.conjugateDual ⟶ Y) :
    top (ofReflection d p) =
      Cylinder.reflected ((rhoOnSliceBundle d.vec d.unit d.rank X).trans (restriction (X :=
        X.conjugateDual) p)) := by
  let k : X.SliceSpace ≃ₜ Y.SliceSpace := restriction (X := X.conjugateDual) p
  have h' : (Collar.zeroSliceGerm p).trans Y.zeroChart =
      X.zeroChart.trans (Cylinder.translationProd 0 0 k) := zeroSliceGerm_zeroChart p
  have h : (zeroSliceReflection d.vec d.unit d.rank X).trans X.zeroChart =
      X.zeroChart.trans (Cylinder.reflectionProd 0 0 (rhoOnSliceBundle d.vec d.unit d.rank X)) := by
    rw [Cylinder.reflectionProd_zero]
    exact zeroSliceReflection_zeroChart d.vec d.unit d.rank X
  have ht := reverse_transport X.zeroChart Y.zeroChart (zeroSliceReflection d.vec d.unit d.rank X)
    (Collar.zeroSliceGerm (X := X.conjugateDual) p) (rhoOnSliceBundle d.vec d.unit d.rank X) k h h'
  rw [Cylinder.reflectionProd_zero] at ht
  rw [top, zeroSliceGerm_ofReflection]
  exact ht

/-- The germ in product coordinates determines the signed bundle map. -/
theorem top_injective : Function.Injective (top (d := d) (X := X) (Y := Y)) := by
  intro f g h
  rcases isEmpty_or_nonempty X.SliceSpace with hX | hX
  · exact ext fun x => isEmptyElim (X.product x).2
  rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;>
    rcases g.normalForm with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · rw [top_ofTimePreserving, top_ofTimePreserving] at h
    have hpq := ((Cylinder.signed_eq_iff false false (restriction p) (restriction q)).mp h).1
    exact congrArg (ofTimePreserving d) (restriction_injective hpq)
  · rw [top_ofTimePreserving, top_ofReflection] at h
    exact (Cylinder.vertical_ne_reflected _ _ h).elim
  · rw [top_ofReflection, top_ofTimePreserving] at h
    exact (Cylinder.vertical_ne_reflected _ _ h.symm).elim
  · rw [top_ofReflection, top_ofReflection] at h
    let k := rhoOnSliceBundle d.vec d.unit d.rank X
    have he := ((Cylinder.signed_eq_iff true true (k.trans (restriction (X := X.conjugateDual) p))
      (k.trans (restriction (X := X.conjugateDual) q))).mp h).1
    have hpq : restriction p = restriction q := by
      apply Homeomorph.ext
      intro y
      obtain ⟨x,rfl⟩ := k.surjective y
      exact congrArg (fun z : X.SliceSpace ≃ₜ Y.SliceSpace => z x) he
    exact congrArg (ofReflection d (X := X)) (restriction_injective hpq)

end Wormholes.PinPlus.PinC.CollarIso
