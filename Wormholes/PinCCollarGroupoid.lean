module

public import Wormholes.PinCTimePreservingIso

/-!
# Pinᶜ collar isomorphisms preserving t

Use the product coordinates to express a bundle isomorphism in terms
of its restriction to t = 0. The restriction determines the isomorphism
on the entire strip.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open TimeDependentCoframes

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y Z W : Collar.{r,l,u,v,m,j,a} V L b}


instance sourceGroupoid : Groupoid (Collar.{r,l,u,v,m,j,a} V L b) where
  Hom := TimePreservingIso
  id := TimePreservingIso.refl
  comp := TimePreservingIso.trans
  inv := TimePreservingIso.symm
  id_comp _ := TimePreservingIso.ext fun _ => rfl
  comp_id _ := TimePreservingIso.ext fun _ => rfl
  assoc _ _ _ := TimePreservingIso.ext fun _ => rfl
  comp_inv p := TimePreservingIso.ext fun x => p.map.symm_apply_apply x
  inv_comp p := TimePreservingIso.ext fun y => p.map.apply_symm_apply y

def product (X : Collar V L b) : X.Total ≃ₜ Times b × X.SliceSpace :=
  X.tube.product X.base X.hb

def center (X : Collar V L b) : X.SliceSpace → X.Total :=
  X.tube.center X.base X.hb

theorem product_center (x : X.SliceSpace) : X.product (X.center x) = (zeroTime X.tube.width,x) :=
  X.tube.product_center X.base X.hb x

def onZero (p : X ⟶ Y) (x : X.SliceSpace) : Y.SliceSpace :=
  (Y.product (p.map (X.center x))).2

lemma onZero_eq (p : X ⟶ Y) {f : X.Base → Y.Base} (d : StripMap X.tube Y.tube le_rfl f)
    (hd : d.onStrip X.base X.hb Y.base Y.hb = ⇑p.map) :
    onZero p = d.onSlice X.base X.hb Y.base Y.hb := by
  funext x
  rw [onZero, ← hd]
  change (Y.product (d.onStrip X.base X.hb Y.base Y.hb (X.tube.center X.base X.hb x))).2 = _
  rw [StripMap.onStrip_center]
  exact congrArg Prod.snd (Y.tube.product_center Y.base Y.hb _)

theorem product_map (p : X ⟶ Y) (x : X.Total) :
    Y.product (p.map x) = ((X.product x).1,onZero p (X.product x).2) := by
  obtain ⟨f,d,_,_,_,hd⟩ := p.valid
  rw [onZero_eq p d hd, ← hd]
  exact d.onStrip_product X.base X.hb Y.base Y.hb x

theorem map_center (p : X ⟶ Y) (x : X.SliceSpace) :
    p.map (X.center x) = Y.center (onZero p x) := by
  apply Y.product.injective
  rw [product_map, product_center, product_center]

theorem onZero_ext {p q : X ⟶ Y} (he : ∀ x, onZero p x = onZero q x) : p = q := by
  apply TimePreservingIso.ext
  intro x
  apply Y.product.injective
  rw [product_map, product_map, he]

theorem onZero_id (x : X.SliceSpace) : onZero (𝟙 X) x = x :=
  congrArg Prod.snd (product_center x)

theorem onZero_comp (p : X ⟶ Y) (q : Y ⟶ Z) (x : X.SliceSpace) :
    onZero (p ≫ q) x = onZero q (onZero p x) := by
  change (Z.product (q.map (p.map (X.center x)))).2 = _
  rw [map_center]
  rfl

theorem onZero_germ_ext (p q : X ⟶ Y) (h : ∀ x : X.Total, x.proj.1.val = 0 → p.map x = q.map x) :
    p = q := by
  apply onZero_ext
  intro x
  exact congrArg (fun y => (Y.product y).2) (h (X.center x) rfl)

end Wormholes.PinPlus.PinC.Collar
