module

public import Wormholes.PinCCollarHermitianEquations
public import Wormholes.PinCCollarIsoBase
public import Wormholes.SpatialForgetArrowOfTime
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The underlying spatial manifold of a Pinᶜ collar

Reversing the arrow of time leaves the manifold and the underlying
spatial map unchanged. Reversing it twice and applying the twist
each induce the identity on the spatial manifold.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open CategoryTheory Wormholes.Spatial.Germ

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} {A B : CollarWithReflections.{r,l,u,v,m,j,a} V b d}

def baseFunctor (d : Axis L) : CollarWithReflections.{r,l,u,v,m,j,a} V b d ⥤ TopCat.{m} where
  obj A := TopCat.of A.collar.Base
  map p := TopCat.ofHom ⟨spatial p, (spatial p).continuous⟩
  map_id A := by rw [spatial_id]; rfl
  map_comp p q := by rw [spatial_comp]; rfl

theorem baseFunctor_apply (p : A ⟶ B) (x : A.collar.Base) :
    (baseFunctor d).map p x = spatial p x := rfl

theorem spatial_reverseArrowOfTime (p : A ⟶ B) : spatial ((reverseArrowOfTime d).map p) = spatial p :=
  spatial_unique _ (spatial p) fun x => spatial_proj p x

theorem spatial_reversed_twice (A : CollarWithReflections V b d) :
    spatial (eqToHom A.reversed_twice : A.reversed.reversed ⟶ A) =
      Homeomorph.refl A.collar.Base := by
  apply spatial_unique
  intro x
  exact congrArg (fun k : A.collar.Total ≃ₜ A.collar.Total => (k x).proj.2)
    (reversed_twice_map A)

def baseUnderlyingIso (d : Axis L) :
    reverseArrowOfTime d ⋙ baseFunctor.{r,l,u,v,m,j,a} (V := V) (b := b) d ≅ baseFunctor d :=
  NatIso.ofComponents (fun A => Iso.refl (TopCat.of A.collar.Base)) (by
    intro A B p
    apply TopCat.ext
    intro x
    exact congrArg (fun e : A.collar.Base ≃ₜ B.collar.Base => e x) (spatial_reverseArrowOfTime p))

def baseInterface (d : Axis L) :
    Outward.ForgetArrowOfTime (boundaryData d) (baseFunctor.{r,l,u,v,m,j,a} (V := V) (b := b) d) where
  underlyingIso := baseUnderlyingIso d
  twice A := by
    apply TopCat.ext
    intro x
    exact congrArg (fun e : A.collar.Base ≃ₜ A.collar.Base => e x) (spatial_reversed_twice A).symm

theorem baseInterface_underlyingIso (A : CollarWithReflections V b d) (x : A.collar.Base) :
    (baseInterface d).underlyingIso.hom.app A x = x := rfl

theorem spatial_twist (A : CollarWithReflections V b d) :
    spatial A.twist = Homeomorph.refl A.collar.Base := by
  apply spatial_unique
  intro x
  have ht := congrArg (fun y : A.collar.Total => y.proj.2) (Collar.twist_apply x)
  exact ht

theorem baseFunctor_twist (A : CollarWithReflections V b d) :
    (baseFunctor d).map ((boundaryData d).twistIso.hom.app A) = 𝟙 ((baseFunctor d).obj A) := by
  apply TopCat.ext
  intro x
  exact congrArg (fun e : A.collar.Base ≃ₜ A.collar.Base => e x) (spatial_twist A)

end Wormholes.PinPlus.PinC.CollarWithReflections
