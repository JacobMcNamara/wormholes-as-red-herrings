module

public import Wormholes.PinCCollarHermitianEquations
public import Wormholes.PinCCollarIsoBase
public import Wormholes.SpatialForgetArrowOfTime
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The central slice of a signed collar

The interface is the total space of the central principal bundle.
Changing the coorientation leaves this space and the restrictions
of changes unchanged. The twist still acts by the deck change.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open CategoryTheory Wormholes.Spatial.Germ Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {A B : CollarWithReflections.{r,l,u,v,m,j,a} V b d}

def sliceFunctor (d : Axis L) : CollarWithReflections.{r,l,u,v,m,j,a} V b d ⥤ TopCat.{max r m} where
  obj A := TopCat.of A.collar.SliceSpace
  map f := TopCat.ofHom ⟨sliceMap f, (sliceMap f).continuous⟩
  map_id A := by
    apply TopCat.ext
    intro x
    exact congrArg (fun k : A.collar.SliceSpace ≃ₜ A.collar.SliceSpace => k x) (sliceMap_id A)
  map_comp {A _ C} f g := by
    apply TopCat.ext
    intro x
    exact congrArg (fun k : A.collar.SliceSpace ≃ₜ C.collar.SliceSpace => k x) (sliceMap_comp f g)

theorem sliceFunctor_map (f : A ⟶ B) (x : A.collar.SliceSpace) :
    (sliceFunctor d).map f x = sliceMap f x := rfl

theorem sliceFunctor_twist (A : CollarWithReflections.{r,l,u,v,m,j,a} V b d) (x : A.collar.SliceSpace) :
    (sliceFunctor d).map ((boundaryData d).twistIso.hom.app A) x =
      A.collar.tube.fixed.sliceAct A.collar.base A.collar.hb x (deck V) :=
  twist_zero x

def sliceInterface (d : Axis L) : Outward.ForgetArrowOfTime
    (boundaryData.{r,l,u,v,m,j,a} (V := V) (b := b) d) (sliceFunctor d) where
  underlyingIso := NatIso.ofComponents (fun A => Iso.refl (TopCat.of A.collar.SliceSpace)) (fun _ => rfl)
  twice A := by
    apply TopCat.ext
    intro x
    refine Eq.trans (congrArg Prod.snd (product_center (X := A.collar) x)).symm ?_
    exact congrArg (fun k : A.collar.Total ≃ₜ A.collar.Total =>
      (A.collar.product (k (A.collar.center x))).2) (reversed_twice_map A).symm

theorem sliceInterface_underlyingIso (A : CollarWithReflections.{r,l,u,v,m,j,a} V b d)
    (x : A.collar.SliceSpace) :
    (sliceInterface d).underlyingIso.hom.app A x = x := rfl

private def timeCoord (X : Collar.{r,l,u,v,m,j,a} V L b) (x : X.Total) (s : ℝ) : V :=
  X.tube.coordinates X.base X.hb (X.base x.proj.2) x (s,0)

private theorem timeCoord_injective (X : Collar.{r,l,u,v,m,j,a} V L b) (x : X.Total) :
    Function.Injective (timeCoord X x) := by
  intro s t h
  unfold timeCoord TimeDependentCoframes.coordinates at h
  exact congrArg Prod.fst ((X.tube.coframeAt _ _).injective (LinearIsometryEquiv.injective _ h))

private theorem timeCoord_ofTimePreserving {X Y : Collar.{r,l,u,v,m,j,a} V L b}
    (p : X ⟶ Y) (x : X.Total) (s : ℝ) : timeCoord Y (p.map x) s = timeCoord X x s := by
  obtain ⟨k, _, _, hk⟩ := baseMap_witness p
  have h := k.onStrip_coordinates X.base X.hb Y.base Y.hb _ _ x
    (X.hb x.proj.2) (Y.hb (baseMap p x.proj.2)) (s,0)
  rw [hk] at h
  simp only [TimeDependentCoframes.StripMap.derivative, map_zero] at h
  unfold timeCoord
  rw [baseMap_total_proj]
  exact h

private theorem sign_coordinates (f : A ⟶ B) :
    ∃ ε : Bool, f.HasTimeSign ε ∧ ∀ x : A.collar.Total,
      timeCoord B.collar (f.map x) (if ε then -1 else 1) = timeCoord A.collar x 1 := by
  rcases f.normalForm with ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact ⟨false, CollarIso.ofTimePreserving_timeSign d p, fun x => timeCoord_ofTimePreserving p x 1⟩
  · refine ⟨true, CollarIso.ofReflection_timeSign d p, fun x => ?_⟩
    refine (timeCoord_ofTimePreserving p (d.reflection A.collar x) (-1)).trans ?_
    exact A.collar.tube.reflect_coordinates A.collar.base A.collar.hb
      d.vec d.unit d.rank A.collar.unitDet A.collar.unitNormal A.collar.timeNormal _ x (A.collar.hb _) 1 0

/-- The time sign of a change at a point can be read from the coframe there.
The second product coordinate propagates by translation. -/
theorem sliceMap_injective : Function.Injective (sliceMap (A := A) (B := B)) := by
  intro f g he
  obtain ⟨ε, hε, hf⟩ := sign_coordinates f
  obtain ⟨δ, hδ, hg⟩ := sign_coordinates g
  apply hom_ext
  intro x
  apply B.collar.product.injective
  refine Prod.ext (Subtype.ext ?_) ?_
  · let y := A.collar.center (A.collar.product x).2
    have hy : f.map y = g.map y := by unfold y; rw [map_center, map_center, he]
    have hh := hf y
    rw [hy] at hh
    have hs := timeCoord_injective B.collar (g.map y) (hh.trans (hg y).symm)
    have hεδ : ε = δ := by cases ε <;> cases δ <;> first | rfl | norm_num at hs
    exact (hε x).trans (hεδ ▸ (hδ x).symm)
  · rw [product_map_snd, product_map_snd, he]

instance sliceFunctor_faithful (d : Axis L) :
    (sliceFunctor.{r,l,u,v,m,j,a} (V := V) (b := b) d).Faithful where
  map_injective {A B f g} h := by
    apply sliceMap_injective
    apply Homeomorph.ext
    intro x
    exact congrArg (fun k : TopCat.of A.collar.SliceSpace ⟶ TopCat.of B.collar.SliceSpace => k x) h

end Wormholes.PinPlus.PinC.CollarWithReflections
