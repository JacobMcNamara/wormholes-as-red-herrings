module

public import Wormholes.PinCCollarBase
public import Wormholes.GermCylinderPushout

/-!
# Gluing the principal bundles of coupled cylinders

The two inclusions into the combined cylinder lie over the base
inclusions and commute with the right action. A continuous map glued
from two compatible equivariant bundle maps is again equivariant
and covers the glued map of the bases.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open CategoryTheory Wormholes.Spatial.Germ.Cylinder

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y : Collar.{r,l,u,v,m,j,a} V L b} {s t : ℝ}

def cylinderProj (X : Collar V L b) (s : ℝ) (x : CylinderSpace s X.SliceSpace) : CylinderSpace s X.Base :=
  (x.1,x.2.proj)

def cylinderAct (X : Collar V L b) (s : ℝ) (x : CylinderSpace s X.SliceSpace)
    (g : pinC V) : CylinderSpace s X.SliceSpace :=
  (x.1,X.tube.fixed.sliceAct X.base X.hb x.2 g)

variable (X)

theorem continuous_cylinderProj (s : ℝ) : Continuous (X.cylinderProj s) :=
  continuous_fst.prodMk ((X.tube.fixed.sliceCore X.base X.hb).continuous_proj.comp continuous_snd)

theorem continuous_cylinderAct (s : ℝ) :
    Continuous (fun x : CylinderSpace s X.SliceSpace × pinC V => X.cylinderAct s x.1 x.2) :=
  continuous_fst.fst.prodMk ((X.tube.fixed.slice.continuous_act X.tube.isOpen X.base X.hb
    X.tube.fixed.sliceContinuous).comp (continuous_fst.snd.prodMk continuous_snd))

theorem cylinderProj_act (x : CylinderSpace s X.SliceSpace) (g : pinC V) :
    X.cylinderProj s (X.cylinderAct s x g) = X.cylinderProj s x := rfl

theorem cylinderAct_one (x : CylinderSpace s X.SliceSpace) : X.cylinderAct s x 1 = x :=
  Prod.ext rfl (X.tube.fixed.slice.act_one X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous x.2)

theorem cylinderAct_mul (x : CylinderSpace s X.SliceSpace) (g k : pinC V) :
    X.cylinderAct s (X.cylinderAct s x g) k = X.cylinderAct s x (g * k) :=
  Prod.ext rfl (X.tube.fixed.slice.act_mul X.tube.isOpen X.base X.hb
    X.tube.fixed.sliceContinuous x.2 g k)

theorem cylinderProj_surjective (s : ℝ) : Function.Surjective (X.cylinderProj s) :=
  fun x => ⟨(x.1,⟨x.2,(1 : pinC V)⟩),rfl⟩

theorem existsUnique_cylinderAct (x y : CylinderSpace s X.SliceSpace) (h : X.cylinderProj s x =
    X.cylinderProj s y) :
    ∃! g : pinC V, X.cylinderAct s x g = y := by
  obtain ⟨g,hg,hu⟩ := X.tube.fixed.slice.existsUnique_act X.tube.isOpen X.base X.hb
    X.tube.fixed.sliceContinuous x.2 y.2 (congrArg Prod.snd h)
  have ht := congrArg Prod.fst h
  exact ⟨g,Prod.ext ht hg,fun k hk => hu k (congrArg Prod.snd hk)⟩

theorem cylinderLeft_proj (s : ℝ) (ht : 0 < t) (x : CylinderSpace s X.SliceSpace) :
    X.cylinderProj (s+t) (cylinderLeft s ht x) = cylinderLeft s ht (X.cylinderProj s x) := rfl

theorem cylinderLeft_act (s : ℝ) (ht : 0 < t) (x : CylinderSpace s X.SliceSpace) (g : pinC V) :
    cylinderLeft s ht (X.cylinderAct s x g) = X.cylinderAct (s+t) (cylinderLeft s ht x) g := rfl

variable {X} (p : X ⟶ Y)

theorem cylinderRight_proj (hs : 0 < s) (t : ℝ) (y : CylinderSpace t Y.SliceSpace) :
    X.cylinderProj (s+t) (cylinderRight hs t (restriction p) y) =
      cylinderRight hs t (baseMap p) (Y.cylinderProj t y) := by
  have he := baseMap_proj (Groupoid.inv p) y.2
  rw [baseMap_inv] at he
  exact Prod.ext rfl he

theorem cylinderRight_act (hs : 0 < s) (t : ℝ) (y : CylinderSpace t Y.SliceSpace) (g : pinC V) :
    cylinderRight hs t (restriction p) (Y.cylinderAct t y g) =
      X.cylinderAct (s+t) (cylinderRight hs t (restriction p) y) g :=
  Prod.ext rfl (restriction_act (Groupoid.inv p) y.2 g)

variable (hs : 0 < s) (ht : 0 < t) {T B : Type*} [TopologicalSpace T] [TopologicalSpace B]
  (u : C(CylinderSpace s X.SliceSpace, T)) (v : C(CylinderSpace t Y.SliceSpace, T))
  (h : ∀ x, u (cylinderEnd hs x) = v (cylinderStart ht (restriction p x)))

local notation "gluedCylinder" => cylinderGlue hs ht (restriction p) u v h

theorem cylinderGlue_act (ρ : T → pinC V → T)
    (hu : ∀ x g, u (X.cylinderAct s x g) = ρ (u x) g)
    (hv : ∀ y g, v (Y.cylinderAct t y g) = ρ (v y) g)
    (x : CylinderSpace (s+t) X.SliceSpace) (g : pinC V) :
    gluedCylinder (X.cylinderAct (s+t) x g) = ρ (gluedCylinder x) g := by
  rcases cylinder_cover hs ht (restriction p) x with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · rw [← cylinderLeft_act, cylinderGlue_left, cylinderGlue_left, hu]
  · rw [← cylinderRight_act, cylinderGlue_right, cylinderGlue_right, hv]

variable (π : T → B) (u₀ : C(CylinderSpace s X.Base, B)) (v₀ : C(CylinderSpace t Y.Base, B))
  (h₀ : ∀ x, u₀ (cylinderEnd hs x) = v₀ (cylinderStart ht (baseMap p x)))

theorem cylinderGlue_proj
    (hu : ∀ x, π (u x) = u₀ (X.cylinderProj s x))
    (hv : ∀ y, π (v y) = v₀ (Y.cylinderProj t y))
    (x : CylinderSpace (s+t) X.SliceSpace) :
    π (gluedCylinder x) = cylinderGlue hs ht (baseMap p) u₀ v₀ h₀ (X.cylinderProj (s+t) x) := by
  rcases cylinder_cover hs ht (restriction p) x with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · rw [cylinderLeft_proj, cylinderGlue_left, cylinderGlue_left, hu]
  · rw [cylinderRight_proj, cylinderGlue_right, cylinderGlue_right, hv]

include h in
theorem cylinderGlue_base_seam
    (hu : ∀ x, π (u x) = u₀ (X.cylinderProj s x))
    (hv : ∀ y, π (v y) = v₀ (Y.cylinderProj t y)) (x : X.Base) :
    u₀ (cylinderEnd hs x) = v₀ (cylinderStart ht (baseMap p x)) := by
  let y : X.SliceSpace := ⟨x,(1 : pinC V)⟩
  have he := congrArg π (h y)
  rw [hu, hv] at he
  change u₀ (cylinderEnd hs x) = v₀ (cylinderStart ht (restriction p y).proj) at he
  rw [baseMap_proj] at he
  exact he

include h in
theorem cylinder_bundle_pushout (ρ : T → pinC V → T)
    (hu : ∀ x, π (u x) = u₀ (X.cylinderProj s x))
    (hv : ∀ y, π (v y) = v₀ (Y.cylinderProj t y))
    (hu' : ∀ x g, u (X.cylinderAct s x g) = ρ (u x) g)
    (hv' : ∀ y g, v (Y.cylinderAct t y g) = ρ (v y) g) :
    ∃! f : C(CylinderSpace (s+t) X.SliceSpace,T),
      (∀ x, f (cylinderLeft s ht x) = u x) ∧
      (∀ y, f (cylinderRight hs t (restriction p) y) = v y) ∧
      (∀ x g, f (X.cylinderAct (s+t) x g) = ρ (f x) g) ∧
      (∀ x, π (f x) = cylinderGlue hs ht (baseMap p) u₀ v₀
          (cylinderGlue_base_seam p hs ht u v h π u₀ v₀ hu hv) (X.cylinderProj (s+t) x)) := by
  refine ⟨gluedCylinder, ⟨cylinderGlue_left hs ht (restriction p) u v h, cylinderGlue_right hs ht (restriction p) u v h,
    cylinderGlue_act p hs ht u v h ρ hu' hv', cylinderGlue_proj p hs ht u v h π u₀ v₀ _ hu hv⟩, ?_⟩
  intro f hf
  apply ContinuousMap.ext
  intro x
  rcases cylinder_cover hs ht (restriction p) x with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · rw [hf.1, cylinderGlue_left]
  · rw [hf.2.1, cylinderGlue_right]

end Wormholes.PinPlus.PinC.Collar
