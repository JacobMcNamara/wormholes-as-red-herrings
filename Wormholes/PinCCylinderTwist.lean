module

public import Wormholes.PinCCoverRhoIdentities
public import Wormholes.PinCCylinderConnection
public import Wormholes.GermCylinderAction
public import Wormholes.GermCylinderUnion

/-!
# The twist on the ends of a Pinᶜ cylinder

By the equations for ρ, the difference between the two composites
on the boundary is represented by θ. Applying θ again gives the
identity, already on the boundary identifications. Changing both
ends by θ leaves the cylinder unchanged by (3.23)–(3.24).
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

open Cylinder BordismRep


variable (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

open OrientedCoverWithNormal

/-- The composite ρ_{X̄^∨} ∘ ρ_X on the cover, with codomain X̄̄. -/
def doubleRho (X : Collar V L b) : coverWithNormal unitVector X ⟶
    (coverWithNormal unitVector X).conjugate.conjugate :=
  comparison (rho unitVector he hL X) (rhoOnConjugateDual unitVector he hL X)

/-- The composite (ρ_{X̄}^∨)⁻¹ ∘ ρ_X on the cover, with codomain X̄̄. -/
def inverseDualCompRho (X : Collar V L b) : coverWithNormal unitVector X ⟶
    (coverWithNormal unitVector X).conjugate.conjugate :=
  comparison (rho unitVector he hL X) ((OrientedCoverWithNormal.reverseArrowOfTime V).map (rhoOnConjugate
    unitVector he hL X))

theorem existsUnique_twist (X : Collar.{r,l,u,v,m,j,a} V L b) :
    ∃! p : X ⟶ X, inverseDualCompRho unitVector he hL X = inducedCoverMap unitVector p ≫
      doubleRho unitVector he hL X :=
  ⟨twist X,(inverseDualCompRho_eq_comp_doubleRho_iff unitVector he hL X _).mpr rfl,fun _ h =>
    (inverseDualCompRho_eq_comp_doubleRho_iff unitVector he hL X _).mp h⟩

theorem boundaryIdentifications_twist_twice (p : X ⟶ X)
    (hp : inverseDualCompRho unitVector he hL X = inducedCoverMap unitVector p ≫ doubleRho unitVector he hL X)
    (c : BoundaryIdentifications Y X) :
    change (𝟙 Y) p (change (𝟙 Y) (twist X) c) = c := by
  have h : twist X ≫ p = 𝟙 X := by rw [(inverseDualCompRho_eq_comp_doubleRho_iff unitVector he hL X p).mp hp, twist_square]
  have h' : inv p ≫ inv (twist X) = 𝟙 X := by
    have k := congrArg Groupoid.inv h
    simpa [Groupoid.inv_eq_inv] using k
  simp [change, ← Category.assoc, h']

theorem endChart_twist_twice (p : X ⟶ X)
    (hp : inverseDualCompRho unitVector he hL X = inducedCoverMap unitVector p ≫ doubleRho unitVector he hL X)
    (c : BoundaryIdentifications Y X) (s : ℝ) :
    (zeroSliceGerm p).symm.trans ((zeroSliceGerm (twist X)).symm.trans (endChart c.outgoingIso s)) =
      endChart c.outgoingIso s := by
  have h : twist X ≫ p = 𝟙 X := by rw [(inverseDualCompRho_eq_comp_doubleRho_iff unitVector he hL X p).mp hp, twist_square]
  have h' : inv p ≫ inv (twist X) = 𝟙 X := by
    simpa [Groupoid.inv_eq_inv] using congrArg Groupoid.inv h
  rw [← zeroSliceGerm_inv, ← zeroSliceGerm_inv, ← endChart_comp, ← endChart_comp,
    ← Category.assoc, h', Category.id_comp]

theorem cylinder_relabel_twice (p : X ⟶ X)
    (hp : inverseDualCompRho unitVector he hL X = inducedCoverMap unitVector p ≫ doubleRho unitVector he hL X)
    (c : ProductCylinder Y X) : (c.relabel (twist X)).relabel p = c := by
  rw [ProductCylinder.relabel_comp, (inverseDualCompRho_eq_comp_doubleRho_iff unitVector he hL X p).mp hp,
    twist_square, ProductCylinder.relabel_id]

theorem simultaneous_twist (c : ProductCylinder X Y) :
    (c.relabel (twist Y)).reindex (twist X) = c :=
  ProductCylinder.simultaneous_twist twistIso c

theorem inducedCoverMap_twist_inverseDualCompRho (X : Collar.{r,l,u,v,m,j,a} V L b) :
    inducedCoverMap unitVector (twist X) ≫ inverseDualCompRho unitVector he hL X ≫
      inv (doubleRho unitVector he hL X) =
      𝟙 (coverWithNormal unitVector X) := by
  have h : inverseDualCompRho unitVector he hL X = inducedCoverMap unitVector (twist X) ≫
    doubleRho unitVector he hL X :=
    (inverseDualCompRho_eq_comp_doubleRho_iff unitVector he hL X _).mpr rfl
  rw [h, Category.assoc, IsIso.hom_inv_id, Category.comp_id, inducedCoverMap_twist, interchange_square]

theorem cylinder_twist_nontrivial (hx : Nonempty X.Base) (c : ProductCylinder Y X) :
    c.relabel (twist X) ≠ c := by
  intro hc
  have hz : post (twist X) c.boundary = c.boundary := congrArg ProductCylinder.boundary hc
  have heq : twist X = 𝟙 X :=
    post_injective c.boundary (hz.trans (post_id c.boundary).symm)
  obtain ⟨x⟩ := hx
  have ha := congrArg (fun p : X ⟶ X => onZero p (⟨x,(1 : pinC V)⟩ : X.SliceSpace)) heq
  rw [twist_zero, onZero_id] at ha
  have hd : (1 : pinC V) * deck V = 1 :=
    congrArg (fun z : X.SliceSpace => (z.snd : pinC V)) ha
  rw [one_mul] at hd
  exact deck_ne_one hd

end Wormholes.PinPlus.PinC.Collar
