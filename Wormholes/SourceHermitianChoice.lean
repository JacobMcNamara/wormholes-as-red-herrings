module

public import Wormholes.SourceHermitianObject
public import Wormholes.SourceSliceTwist
public import Wormholes.SourcePinPlusIdentities

/-!
# Admissible Hermitian structures (§§3.2–3.2.1)

An object consists of a spatial 𝓧-manifold X and an admissible
Hermitian structure ρ_X : X ⟶ X̄^∨. Its morphisms are the unitary
isomorphisms. Conjugation must specify a Hermitian structure on X̄.
The structure on X̄^∨ is induced by ρ_X itself. The Pin⁺ convention
gives ρ_{X̄^∨} ∘ ρ_X = id_X.

The twist is θ_X = (ρ_{X̄}^∨)⁻¹ ∘ ρ_X. Requiring ρ_{X̄} to
be the conjugate of ρ_X would force θ_X = 1. The proof below
derives the corrected identities of §3.2 and Appendix A.

On the groupoid before choosing ρ, `barFunctor` is conjugation and
`dualFunctor` sends X to X^∨ and u to (u^∨)⁻¹. Their composite sends
X to X̄^∨. On objects with ρ the corresponding functors are `bar`,
`reverseArrowOfTime` and `conjugateDual`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source
open CategoryTheory Spatial
universe u v

variable {Component : Type u} [Groupoid.{v} Component] {P : Component ⥤ Component} {R : HermitianPredicate P}

namespace HermitianObject

theorem self_transport (X : HermitianObject R) :
    transportRho P X.rho X.rho = P.map X.rho := by
  unfold transportRho
  rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp]

/-- The conjugate dual carries the Hermitian structure obtained
by transport along ρ itself. -/
def conjugateDual (h : StableUnderTransport R) : HermitianObject R ⥤ HermitianObject R where
  obj X := ⟨P.obj X.obj, P.map X.rho, by rw [← X.self_transport]; exact h _ X.allowed⟩
  map {X Y} f := ⟨P.map f.hom,by rw [← P.map_comp, f.square, P.map_comp]⟩
  map_id _ := UnitaryIso.ext (P.map_id _)
  map_comp f g := UnitaryIso.ext (P.map_comp f.hom g.hom)

theorem conjugateDual_rho (h : StableUnderTransport R) (X : HermitianObject R) :
    ((conjugateDual h).obj X).rho = P.map X.rho := rfl

theorem conjugateDual_forget (h : StableUnderTransport R) :
    conjugateDual h ⋙ forget R = forget R ⋙ P := rfl

def rhoIso (h : StableUnderTransport R) : 𝟭 (HermitianObject R) ≅ conjugateDual h :=
  NatIso.ofComponents (fun X => asIso (show X ⟶ (conjugateDual h).obj X from ⟨X.rho,rfl⟩))
    (fun {_ _} f => UnitaryIso.ext f.square)

theorem conjugateDual_square (h : StableUnderTransport R) (p : P ⋙ P = 𝟭 Component) :
    conjugateDual h ⋙ conjugateDual h = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun X => HermitianObject.ext (Functor.congr_obj p X.obj) ?_) ?_
  · change _ ≫ X.rho = ((conjugateDual h).obj ((conjugateDual h).obj X)).rho ≫ _
    erw [conjugateDual_rho,conjugateDual_rho,eqToHom_map]
    have a := Functor.congr_hom p X.rho
    change P.map (P.map X.rho) = _ at a
    erw [a,Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
    rfl
  · intro X Y f
    apply (forget R).map_injective
    erw [Functor.map_comp, Functor.map_comp, eqToHom_map (forget R), eqToHom_map (forget R)]
    exact Functor.congr_hom p f.hom

end HermitianObject

/-- Choose ρ at the conjugate object. The last field says conjugation
takes unitary isomorphisms to unitary isomorphisms. -/
structure HermitianConjugation (barFunctor : Component ⥤ Component) (R : HermitianPredicate P) where
  /-- The Hermitian structure ρ_{X̄} on the conjugate spatial manifold.
  Its relation to the conjugate of ρ_X involves the twist θ_{X̄}. -/
  rhoOnConjugate : ∀ X : HermitianObject R, barFunctor.obj X.obj ⟶ P.obj (barFunctor.obj X.obj)
  admissible : ∀ X, R (barFunctor.obj X.obj) (rhoOnConjugate X)
  unitary : ∀ {X Y : HermitianObject R} (u : X ⟶ Y),
    barFunctor.map u.hom ≫ rhoOnConjugate Y = rhoOnConjugate X ≫ P.map (barFunctor.map u.hom)

namespace HermitianConjugation
variable {barFunctor : Component ⥤ Component} (b : HermitianConjugation barFunctor R)

def bar : HermitianObject R ⥤ HermitianObject R where
  obj X := ⟨barFunctor.obj X.obj,b.rhoOnConjugate X,b.admissible X⟩
  map f := ⟨barFunctor.map f.hom,b.unitary f⟩
  map_id _ := HermitianObject.UnitaryIso.ext (barFunctor.map_id _)
  map_comp f g := HermitianObject.UnitaryIso.ext (barFunctor.map_comp f.hom g.hom)

theorem bar_forget : b.bar ⋙ HermitianObject.forget R = HermitianObject.forget R ⋙ barFunctor := rfl

end HermitianConjugation

/-- Choose which pairs (X,ρ) are admissible and how to conjugate them.
`doubleRho_eq_id` is the Pin⁺ equation ρ_{X̄^∨} ∘ ρ_X = 1_X with
the object identifications written out. The last two equations
concern objects. The corresponding functor identities follow below. -/
structure HermitianChoice (barFunctor dualFunctor : Component ⥤ Component) (hbar : barFunctor ⋙ barFunctor =
    𝟭 Component)
    (hdual : dualFunctor ⋙ dualFunctor = 𝟭 Component) (comm : barFunctor ⋙ dualFunctor =
      dualFunctor ⋙ barFunctor) where
  allowed : HermitianPredicate (barFunctor ⋙ dualFunctor)
  transport : StableUnderTransport allowed
  doubleRho_eq_id : ∀ X : HermitianObject allowed, X.rho ≫ (barFunctor ⋙ dualFunctor).map X.rho =
    eqToHom (show X.obj = (barFunctor ⋙ dualFunctor).obj ((barFunctor ⋙ dualFunctor).obj X.obj) from
      (Functor.congr_obj (show (barFunctor ⋙ dualFunctor) ⋙ (barFunctor ⋙ dualFunctor) = 𝟭 _ from by
        rw [Functor.assoc, ← Functor.assoc dualFunctor, ← comm, Functor.assoc, hdual,
          Functor.comp_id, hbar]) X.obj).symm)
  conjugate : HermitianConjugation barFunctor allowed
  involutive : ∀ X, conjugate.bar.obj (conjugate.bar.obj X) = X
  compatible : ∀ X, (HermitianObject.conjugateDual transport).obj (conjugate.bar.obj X) =
    conjugate.bar.obj ((HermitianObject.conjugateDual transport).obj X)

namespace HermitianChoice

variable {barFunctor dualFunctor : Component ⥤ Component} {hbar : barFunctor ⋙ barFunctor = 𝟭 Component}
  {hdual : dualFunctor ⋙ dualFunctor = 𝟭 Component}
  {comm : barFunctor ⋙ dualFunctor = dualFunctor ⋙ barFunctor} (D : HermitianChoice barFunctor dualFunctor
    hbar hdual comm)

abbrev Object := HermitianObject D.allowed
abbrev inclusion : D.Object ⥤ Component := HermitianObject.forget D.allowed
abbrev bar : D.Object ⥤ D.Object := D.conjugate.bar
/-- Send (X, ρ_X) to the conjugate dual with its induced Hermitian structure. -/
abbrev conjugateDual : D.Object ⥤ D.Object := HermitianObject.conjugateDual D.transport
/-- The dual X^∨ reverses the arrow of time. The inverse on
isomorphisms u ↦ (u^∨)⁻¹ makes this a covariant functor. -/
def reverseArrowOfTime : D.Object ⥤ D.Object := D.bar ⋙ D.conjugateDual

theorem bar_inclusion : D.bar ⋙ D.inclusion = D.inclusion ⋙ barFunctor := rfl
theorem conjugateDual_inclusion : D.conjugateDual ⋙ D.inclusion = D.inclusion ⋙ (barFunctor ⋙ dualFunctor) := rfl

theorem reverseArrowOfTime_inclusion : D.reverseArrowOfTime ⋙ D.inclusion = D.inclusion ⋙ dualFunctor := by
  rw [reverseArrowOfTime,Functor.assoc,D.conjugateDual_inclusion,← Functor.assoc,D.bar_inclusion,
    Functor.assoc,← Functor.assoc barFunctor,hbar,Functor.id_comp]

theorem bar_sq : D.bar ⋙ D.bar = 𝟭 _ := by
  refine CategoryTheory.Functor.ext D.involutive ?_
  intro X Y f
  apply D.inclusion.map_injective
  erw [Functor.map_comp,Functor.map_comp,eqToHom_map,eqToHom_map]
  exact Functor.congr_hom hbar f.hom

theorem conjugateDual_sq : D.conjugateDual ⋙ D.conjugateDual = 𝟭 _ := by
  apply HermitianObject.conjugateDual_square
  rw [Functor.assoc, ← Functor.assoc dualFunctor, ← comm, Functor.assoc, hdual, Functor.comp_id, hbar]

theorem bar_conjugateDual : D.bar ⋙ D.conjugateDual = D.conjugateDual ⋙ D.bar := by
  refine CategoryTheory.Functor.ext D.compatible ?_
  intro X Y f
  apply D.inclusion.map_injective
  erw [Functor.map_comp,Functor.map_comp,eqToHom_map,eqToHom_map]
  have h : barFunctor ⋙ (barFunctor ⋙ dualFunctor) =
    (barFunctor ⋙ dualFunctor) ⋙ barFunctor := by rw [Functor.assoc,← comm]
  exact Functor.congr_hom h f.hom

theorem bar_reverseArrowOfTime : D.bar ⋙ D.reverseArrowOfTime = D.conjugateDual := by
  rw [reverseArrowOfTime,← Functor.assoc,D.bar_sq,Functor.id_comp]

theorem commute : D.bar ⋙ D.reverseArrowOfTime = D.reverseArrowOfTime ⋙ D.bar := by
  rw [reverseArrowOfTime,D.bar_conjugateDual,← Functor.assoc,D.bar_conjugateDual]

theorem reverseArrowOfTime_sq : D.reverseArrowOfTime ⋙ D.reverseArrowOfTime = 𝟭 _ := by
  rw [reverseArrowOfTime,Functor.assoc,← Functor.assoc D.conjugateDual,← D.bar_conjugateDual,
    Functor.assoc, D.conjugateDual_sq,Functor.comp_id,D.bar_sq]

def rho : 𝟭 D.Object ≅ D.bar ⋙ D.reverseArrowOfTime :=
  HermitianObject.rhoIso D.transport ≪≫ eqToIso D.bar_reverseArrowOfTime.symm

def data : Boundary.HermitianData D.Object :=
  Boundary.HermitianData.ofRho D.bar D.reverseArrowOfTime D.bar_sq D.reverseArrowOfTime_sq D.rho

theorem underlying_rho (X : D.Object) :
    D.inclusion.map (D.data.rho.hom.app X) =
      X.rho ≫ eqToHom (congrArg D.inclusion.obj (Functor.congr_obj D.bar_reverseArrowOfTime X).symm) := by
  change D.inclusion.map ((HermitianObject.rhoIso D.transport).hom.app X ≫
    (eqToHom D.bar_reverseArrowOfTime.symm).app X) = _
  rw [eqToHom_app, D.inclusion.map_comp, eqToHom_map]
  rfl

theorem hermitianLaws : D.data.HermitianLaws := by
  apply D.data.hermitianLaws_iff.mpr
  refine ⟨fun X => (Functor.congr_obj (show (D.bar ⋙ D.reverseArrowOfTime) ⋙ (D.bar ⋙ D.reverseArrowOfTime) =
    𝟭 _ by
    rw [D.bar_reverseArrowOfTime, D.conjugateDual_sq]) X).symm, ?_⟩
  intro X
  apply D.inclusion.map_injective
  erw [D.inclusion.map_comp,eqToHom_map,D.underlying_rho,D.underlying_rho]
  have hu := (eqToHom (Functor.congr_obj D.bar_reverseArrowOfTime X).symm).square
  let e := (Functor.congr_obj D.bar_reverseArrowOfTime X).symm
  change D.inclusion.map (eqToHom e) ≫ _ = _ ≫ (barFunctor ⋙ dualFunctor).map (D.inclusion.map (eqToHom e)) at hu
  erw [eqToHom_map, eqToHom_map, HermitianObject.conjugateDual_rho D.transport X] at hu
  erw [Category.assoc,← Category.assoc (eqToHom _),hu,← Category.assoc,
    ← Category.assoc,D.doubleRho_eq_id]
  erw [eqToHom_trans, eqToHom_trans]

theorem conjugates : D.data.ConjugatesRho D.commute :=
  (D.data.hermitianLaws_iff_conjugatesRho D.commute).mp D.hermitianLaws

theorem balanced : D.data.TwistIdentities D.commute :=
  (D.data.hermitianLaws_iff_twistIdentities D.commute).mp D.hermitianLaws

end HermitianChoice

end Wormholes.Source
