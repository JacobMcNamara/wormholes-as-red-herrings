module

public import Wormholes.PinCCollarWithReflections
public import Wormholes.PinCCollarIsoGerm
public import Wormholes.PinCCollarIsoTimeTranslation

/-!
# Spatial and central restrictions for changes in either time direction

The full strip map covers a unique spatial homeomorphism and is
equivariant on the original principal bundles. Restriction to the
central slice gives a principal bundle homeomorphism over the same
spatial map and determines the second product coordinate at every time.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open CategoryTheory Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {A B C : CollarWithReflections.{r,l,u,v,m,j,a} V b d}

theorem existsUnique_spatial (p : A ⟶ B) :
    ∃! e : A.collar.Base ≃ₜ B.collar.Base, ∀ x : A.collar.Total,
      (p.map x).proj.2 = e x.proj.2 := by
  have h : ∃ e : A.collar.Base ≃ₜ B.collar.Base, ∀ x : A.collar.Total,
      (p.map x).proj.2 = e x.proj.2 := by
    rcases p.valid with ⟨q,hq⟩ | ⟨q,hq⟩
    · rw [← hq]
      refine ⟨baseMap q, fun x => ?_⟩
      rw [baseMap_total_proj]
    · rw [← hq]
      refine ⟨baseMap (X := A.collar.conjugateDual) q,fun x => ?_⟩
      have h := congrArg Prod.snd (baseMap_total_proj q (d.reflection A.collar x))
      exact h
  obtain ⟨e,he⟩ := h
  refine ⟨e,he,fun k hk => Homeomorph.ext fun z => ?_⟩
  let x : A.collar.Total := ⟨(zeroTime A.collar.tube.width,z),(1 : pinC V)⟩
  exact (hk x).symm.trans (he x)

def spatial (p : A ⟶ B) : A.collar.Base ≃ₜ B.collar.Base :=
  (existsUnique_spatial p).exists.choose

theorem spatial_proj (p : A ⟶ B) (x : A.collar.Total) :
    (p.map x).proj.2 = spatial p x.proj.2 :=
  (existsUnique_spatial p).exists.choose_spec x

theorem spatial_unique (p : A ⟶ B) (e : A.collar.Base ≃ₜ B.collar.Base)
    (h : ∀ x : A.collar.Total, (p.map x).proj.2 = e x.proj.2) :
    spatial p = e :=
  (existsUnique_spatial p).unique (spatial_proj p) h

theorem spatial_id (A : CollarWithReflections.{r,l,u,v,m,j,a} V b d) :
    spatial (𝟙 A) = Homeomorph.refl A.collar.Base :=
  spatial_unique _ _ fun _ => rfl

theorem spatial_comp (p : A ⟶ B) (q : B ⟶ C) :
    spatial (p ≫ q) = (spatial p).trans (spatial q) := by
  apply spatial_unique
  intro x
  rw [map_comp,spatial_proj,spatial_proj]
  rfl

theorem spatial_inv (p : A ⟶ B) : spatial (Groupoid.inv p) = (spatial p).symm := by
  apply spatial_unique
  intro y
  apply (spatial p).injective
  rw [← spatial_proj, map_inv, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem map_act (p : A ⟶ B) (x : A.collar.Total) (g : pinC V) :
    p.map (A.collar.tube.act A.collar.base A.collar.hb x g) =
      B.collar.tube.act B.collar.base B.collar.hb (p.map x) g := by
  rcases p.valid with ⟨q,hq⟩ | ⟨q,hq⟩
  · rw [← hq]
    exact Collar.map_act q x g
  · rw [← hq]
    have h := A.collar.tube.reflect_act A.collar.base A.collar.hb d.vec d.unit d.rank
      A.collar.unitDet A.collar.unitNormal x g
    exact (congrArg (fun y : A.collar.Total => q.map y) h).trans
      (Collar.map_act q (d.reflection A.collar x) g)

def atCenter (p : A ⟶ B) (x : A.collar.SliceSpace) : B.collar.SliceSpace :=
  (B.collar.product (p.map (A.collar.center x))).2

theorem atCenter_map (p : A ⟶ B) (x : A.collar.SliceSpace) :
    p.map (A.collar.center x) = B.collar.center (atCenter p x) := by
  apply B.collar.product.injective
  rw [product_center]
  exact Prod.ext (Subtype.ext ((p.map_zeroSlice _).mpr rfl)) rfl

theorem atCenter_continuous (p : A ⟶ B) : Continuous (atCenter p) := by
  have hc : Continuous A.collar.center := by
    have he : A.collar.center = fun x =>
        A.collar.product.symm (zeroTime A.collar.tube.width,x) :=
      funext fun x => A.collar.product.eq_symm_apply.mpr (product_center x)
    rw [he]
    exact A.collar.product.symm.continuous.comp (continuous_const.prodMk continuous_id)
  exact (B.collar.product.continuous.comp (p.map.continuous.comp hc)).snd

def sliceMap (p : A ⟶ B) : A.collar.SliceSpace ≃ₜ B.collar.SliceSpace where
  toFun := atCenter p
  invFun := atCenter (Groupoid.inv p)
  left_inv x := by
    change (A.collar.product (p.map.symm (B.collar.center (atCenter p x)))).2 = x
    rw [← atCenter_map, Homeomorph.symm_apply_apply, product_center]
  right_inv y := by
    change (B.collar.product (p.map (A.collar.center (atCenter (Groupoid.inv p) y)))).2 = y
    rw [← atCenter_map, map_inv, Homeomorph.apply_symm_apply, product_center]
  continuous_toFun := atCenter_continuous p
  continuous_invFun := atCenter_continuous (Groupoid.inv p)

theorem map_center (p : A ⟶ B) (x : A.collar.SliceSpace) :
    p.map (A.collar.center x) = B.collar.center (sliceMap p x) := atCenter_map p x

theorem product_map_snd (p : A ⟶ B) (x : A.collar.Total) :
    (B.collar.product (p.map x)).2 = sliceMap p (A.collar.product x).2 :=
  p.product_snd x

theorem sliceMap_proj (p : A ⟶ B) (x : A.collar.SliceSpace) :
    (sliceMap p x).proj = spatial p x.proj := spatial_proj p (A.collar.center x)

theorem sliceMap_act (p : A ⟶ B) (x : A.collar.SliceSpace) (g : pinC V) :
    sliceMap p (A.collar.tube.fixed.sliceAct A.collar.base A.collar.hb x g) =
      B.collar.tube.fixed.sliceAct B.collar.base B.collar.hb (sliceMap p x) g := by
  change (B.collar.product (p.map (A.collar.tube.act A.collar.base A.collar.hb
    (A.collar.center x) g))).2 = _
  rw [map_act, product, TimeDependentCoframes.product_act]
  rfl

theorem sliceMap_id (A : CollarWithReflections.{r,l,u,v,m,j,a} V b d) :
    sliceMap (𝟙 A) = Homeomorph.refl A.collar.SliceSpace :=
  Homeomorph.ext fun x => congrArg Prod.snd (product_center x)

theorem sliceMap_comp (p : A ⟶ B) (q : B ⟶ C) :
    sliceMap (p ≫ q) = (sliceMap p).trans (sliceMap q) := by
  apply Homeomorph.ext
  intro x
  change (C.collar.product (q.map (p.map (A.collar.center x)))).2 = _
  rw [map_center]
  rfl

theorem sliceMap_inv (p : A ⟶ B) : sliceMap (Groupoid.inv p) = (sliceMap p).symm :=
  Homeomorph.ext fun _ => rfl

end Wormholes.PinPlus.PinC.CollarWithReflections
