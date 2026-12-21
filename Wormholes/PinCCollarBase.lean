module

public import Wormholes.PinCCollarCoverFunctor

/-!
# The underlying spatial map of a change of collars

The action on the slice covers a unique homeomorphism of the spatial
bases. The map can be evaluated on any point of a fiber. Using a
trivialized fiber coordinate to compute it requires no continuous
global section, since every chart witness already covers a homeomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open CategoryTheory TimeDependentCoframes

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y Z : Collar.{r,l,u,v,m,j,a} V L b}

def baseFunction (p : X ⟶ Y) (x : X.Base) : Y.Base :=
  (restriction p ⟨x,(1 : pinC V)⟩).proj

theorem baseFunction_eq (p : X ⟶ Y) {f : X.Base → Y.Base} (d : StripMap X.tube Y.tube le_rfl f)
    (hd : d.onStrip X.base X.hb Y.base Y.hb = ⇑p.map) : baseFunction p = f := by
  funext x
  change (onZero p ⟨x,(1 : pinC V)⟩).proj = f x
  rw [onZero_eq p d hd]
  rfl

theorem baseFunction_isHomeomorph (p : X ⟶ Y) : IsHomeomorph (baseFunction p) := by
  obtain ⟨f,d,hf,_,_,hd⟩ := p.valid
  rw [baseFunction_eq p d hd]
  exact hf

def baseMap (p : X ⟶ Y) : X.Base ≃ₜ Y.Base := (baseFunction_isHomeomorph p).homeomorph

theorem baseMap_eq (p : X ⟶ Y) {f : X.Base → Y.Base} (d : StripMap X.tube Y.tube le_rfl f)
    (hf : IsHomeomorph f) (hd : d.onStrip X.base X.hb Y.base Y.hb = ⇑p.map) :
    baseMap p = hf.homeomorph := Homeomorph.ext (congrFun (baseFunction_eq p d hd))

theorem baseMap_witness (p : X ⟶ Y) :
    ∃ d : StripMap X.tube Y.tube le_rfl (baseMap p), d.PreservesOrientation X.unitDet Y.unitDet ∧
      d.PreservesNormal X.unitNormal Y.unitNormal ∧ d.onStrip X.base X.hb Y.base Y.hb = ⇑p.map := by
  obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
  rw [baseMap_eq p d hf hd]
  exact ⟨d,ho,hn,hd⟩

theorem baseMap_proj (p : X ⟶ Y) (x : X.SliceSpace) :
    (restriction p x).proj = baseMap p x.proj := by
  obtain ⟨d,_,_,hd⟩ := baseMap_witness p
  rw [restriction_eq p d (baseMap p).isHomeomorph hd]
  exact d.onSlice_proj X.base X.hb Y.base Y.hb x

theorem baseMap_total_proj (p : X ⟶ Y) (x : X.Total) :
    (p.map x).proj = (x.proj.1,baseMap p x.proj.2) := by
  obtain ⟨d,_,_,hd⟩ := baseMap_witness p
  rw [← hd]
  exact d.onStrip_proj X.base X.hb Y.base Y.hb x

theorem baseMap_unique (p : X ⟶ Y) (e : X.Base ≃ₜ Y.Base)
    (h : ∀ x : X.SliceSpace, (restriction p x).proj = e x.proj) : baseMap p = e :=
  Homeomorph.ext fun x => h ⟨x,(1 : pinC V)⟩

theorem existsUnique_baseMap (p : X ⟶ Y) :
    ∃! e : X.Base ≃ₜ Y.Base, ∀ x : X.SliceSpace, (restriction p x).proj = e x.proj :=
  ⟨baseMap p, baseMap_proj p, fun e he => (baseMap_unique p e he).symm⟩

theorem baseMap_id (X : Collar.{r,l,u,v,m,j,a} V L b) :
    baseMap (𝟙 X) = Homeomorph.refl X.Base := by
  apply baseMap_unique
  intro x
  exact congrArg (fun y : X.SliceSpace => y.proj) (onZero_id x)

theorem baseMap_comp (p : X ⟶ Y) (q : Y ⟶ Z) :
    baseMap (p ≫ q) = (baseMap p).trans (baseMap q) := by
  apply baseMap_unique
  intro x
  have he : restriction (p ≫ q) x = restriction q (restriction p x) := onZero_comp p q x
  rw [he, baseMap_proj, baseMap_proj]
  rfl

theorem baseMap_inv (p : X ⟶ Y) : baseMap (Groupoid.inv p) = (baseMap p).symm := by
  have he := baseMap_comp (Groupoid.inv p) p
  rw [Groupoid.inv_comp, baseMap_id] at he
  apply Homeomorph.ext
  intro y
  exact (baseMap p).eq_symm_apply.mpr (congrArg (fun e : Y.Base ≃ₜ Y.Base => e y) he.symm)

theorem restriction_act (p : X ⟶ Y) (x : X.SliceSpace) (g : pinC V) :
    restriction p (X.tube.fixed.sliceAct X.base X.hb x g) =
      Y.tube.fixed.sliceAct Y.base Y.hb (restriction p x) g := by
  obtain ⟨d,_,_,hd⟩ := baseMap_witness p
  rw [restriction_eq p d (baseMap p).isHomeomorph hd]
  exact d.onSlice_act X.base X.hb Y.base Y.hb x g

theorem map_act (p : X ⟶ Y) (x : X.Total) (g : pinC V) :
    p.map (X.tube.act X.base X.hb x g) = Y.tube.act Y.base Y.hb (p.map x) g := by
  obtain ⟨d,_,_,hd⟩ := baseMap_witness p
  rw [← hd]
  exact d.onStrip_act X.base X.hb Y.base Y.hb x g

end Wormholes.PinPlus.PinC.Collar
