module

public import Wormholes.SourceHermitianChoice
public import Wormholes.SourceGermRho
public import Wormholes.SourceUnitary

/-!
# Reflection and the twist on a germ of spacetime (§3.2)

An admissible spatial object is a pair (B,ρ_B). Its Hermitian
structure ρ_B : B ⟶ B̄^∨ is a spatial 𝓧-isomorphism, so it preserves
the specified arrows of time. Since the target has the opposite arrow,
it interchanges the two sides of B in the germ of spacetime. It fixes
B pointwise and enters the definition of the adjoint (3.17).

On the germ of spacetime, follow ρ_B by its conjugate to obtain the
identity (`germ_involutive`). Follow it by the Hermitian structure
at B̄ to obtain θ_B (`twistAt_germ`). These equalities include the
identifications of 𝓧-structures. In particular θ_B can act trivially
on points and nontrivially on spin frames.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HermitianChoice

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open SmoothStack SmoothStack.GermRep SmoothStack.GermRep.Bordism Outward

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {conjugation : sources.Conjugation} {boundaryModel : Set ModelSpace}

local notation "germOf" => Functor.obj (germs sources)

abbrev OnSlices (conjugation : sources.Conjugation) (boundaryModel : Set ModelSpace) :=
  HermitianChoice (conjugation.sliceBar boundaryModel) (Slice.reverseArrowOfTime sources boundaryModel)
    (conjugation.sliceBar_square boundaryModel)
    (Slice.reverseArrowOfTime_sq sources boundaryModel) (conjugation.sliceBar_reverseArrowOfTime boundaryModel)

variable (D : OnSlices conjugation boundaryModel)
local notation "componentGerm" => D.inclusion ⋙ Slice.forget sources boundaryModel
local notation "ι" => forgetArrowOfTime D.data D.inclusion D.reverseArrowOfTime_inclusion

/-- Reflection fixes every point of B. It can act nontrivially on
the surrounding germ of spacetime. -/
def FixesSlices : Prop :=
  ∀ (X : D.Object) (x : X.obj.germRep.carrier),
    conjugation.subsetHomeo X.obj.germRep
      (point (Y := conjugation.barGermRep.obj X.obj.germRep) X.rho.iso.hom x) = x

/-- The 𝓧-isomorphism of germs underlying ρ_B. It includes the
identification of 𝓧-structures. -/
def germ (X : D.Object) : germOf X.obj.germRep ≅ conjugation.germBar.obj (germOf X.obj.germRep) :=
  X.rho.iso

theorem germ_involutive (X : D.Object) :
    (D.germ X).hom ≫ conjugation.germBar.map (D.germ X).hom =
      eqToHom (Functor.congr_obj conjugation.germBar_square (germOf X.obj.germRep)).symm := by
  have h := congrArg (Slice.forget sources boundaryModel).map (D.doubleRho_eq_id X)
  erw [CategoryTheory.Functor.map_comp,eqToHom_map] at h
  exact h

theorem rho_germ (X : D.Object) :
    rhoGerm conjugation D.data D.bar_inclusion D.reverseArrowOfTime_inclusion X = (D.germ X).hom := by
  unfold rhoGerm forgetArrowOfTime barComparison
  erw [CategoryTheory.Functor.comp_map,D.underlying_rho,CategoryTheory.Functor.map_comp,
    eqToHom_map, eqToIso.hom,eqToHom_app,eqToIso.hom,eqToHom_app,
    Category.assoc,eqToHom_trans,eqToHom_trans,eqToHom_refl,Category.comp_id]
  rfl

theorem rho_forgetArrowOfTime (Y : D.Object) :
    (componentGerm).map (D.data.rho.hom.app Y) ≫ (ι).underlyingIso.hom.app (D.data.bar.obj Y) = (D.germ Y).hom := by
  unfold forgetArrowOfTime
  erw [CategoryTheory.Functor.comp_map,D.underlying_rho,CategoryTheory.Functor.map_comp,
    eqToHom_map,eqToIso.hom,eqToHom_app, Category.assoc,eqToHom_trans,eqToHom_refl,
    Category.comp_id]
  rfl

theorem forgetArrowOfTime_twistAt {C : Type*} [Groupoid C] (hermitianData : Boundary.HermitianData C)
    {V : Type*} [Category V] {Φ : C ⥤ V} (forgetArrow : ForgetArrowOfTime hermitianData Φ) (X : C) :
    Φ.map (hermitianData.twistOnComponent X) = (Φ.map (hermitianData.rho.hom.app X) ≫
      forgetArrow.underlyingIso.hom.app (hermitianData.bar.obj X)) ≫
      Φ.map (hermitianData.rho.hom.app (hermitianData.bar.obj X)) ≫ forgetArrow.underlyingIso.hom.app
        (hermitianData.bar.obj (hermitianData.bar.obj X)) := by
  have h := congrArg Φ.map (hermitianData.inverseDualCompRho_eq_twistOnComponent X)
  rw [Φ.map_comp, Φ.map_comp (hermitianData.twistOnComponent X),eqToHom_map] at h
  have t := forgetArrow.underlyingIso.hom.naturality (hermitianData.rho.hom.app (hermitianData.bar.obj X))
  erw [Category.assoc,← Category.assoc (forgetArrow.underlyingIso.hom.app _),← t]
  erw [Category.assoc,forgetArrow.twice,eqToHom_map,← Category.assoc,h,Category.assoc,
    eqToHom_trans,eqToHom_refl,Category.comp_id]

theorem twistAt_germ (X : D.Object) :
    (componentGerm).map (D.data.twistOnComponent X) = (D.germ X).hom ≫ (D.germ (D.bar.obj X)).hom := by
  erw [forgetArrowOfTime_twistAt D.data (ι) X,D.rho_forgetArrowOfTime,D.rho_forgetArrowOfTime]
  rfl

/-- To compare with v1, insert k : X ⟶ X̄̄ in (3.19), (A.3) and (A.6)
as in `HermitianData.Equations`. These equations hold precisely when
the map of germs induced by k is the composite of the reflections at
X and X̄, i.e. the map induced by θ_X after identifying X̄̄ with X. -/
theorem equations_iff_germ (X : D.Object)
    (k : X ⟶ D.bar.obj (D.bar.obj X)) :
    D.data.Equations D.hermitianLaws X k ↔
      (componentGerm).map k = (D.germ X).hom ≫ (D.germ (D.bar.obj X)).hom := by
  erw [D.data.equations_iff, ← D.twistAt_germ]
  exact eq_comm.trans (componentGerm).map_injective.eq_iff.symm

theorem twist_germ (X : D.Object) :
    (componentGerm).map (D.data.twistIso.hom.app X) ≫ (D.germ X).hom ≫ conjugation.germBar.map (D.germ X).hom =
      (D.germ X).hom ≫ (D.germ (D.bar.obj X)).hom := by
  erw [D.germ_involutive X, ← D.twistAt_germ, Boundary.HermitianData.twistOnComponent,
    (componentGerm).map_comp (D.data.twistIso.hom.app X), eqToHom_map]
  rfl

/-- The reflection at B̄ equals the conjugate of the reflection at B
exactly when θ_B is the identity. -/
theorem twist_trivial_iff (X : D.Object) :
    D.data.twistIso.hom.app X = 𝟙 X ↔
      (D.germ (D.bar.obj X)).hom = conjugation.germBar.map (D.germ X).hom := by
  erw [← (componentGerm).map_injective.eq_iff, (componentGerm).map_id,
    ← cancel_mono ((D.germ X).hom ≫ conjugation.germBar.map (D.germ X).hom),
    D.twist_germ, Category.id_comp, cancel_epi]
  rfl

/-- θ_B fixes every point of B. This leaves room for a nontrivial
action on the 𝓧-structure, as in the spin example in §3.2. -/
theorem twist_fixes (hf : D.FixesSlices) (X : D.Object)
    (x : X.obj.germRep.carrier) : point (X := X.obj.germRep) (Y := X.obj.germRep)
      ((componentGerm).map (D.data.twistIso.hom.app X)) x = x := by
  let Y := conjugation.barGermRep.obj X.obj.germRep
  let Z := conjugation.barGermRep.obj Y
  let f : germOf X.obj.germRep ⟶ germOf Y := (D.germ X).hom
  let g : germOf Y ⟶ germOf Z := (D.germ (D.bar.obj X)).hom
  let t : germOf X.obj.germRep ⟶ germOf X.obj.germRep := (componentGerm).map (D.data.twistIso.hom.app X)
  have k : t ≫ f ≫ conjugation.germBar.map f = f ≫ g := D.twist_germ X
  have e := congrArg (fun u : germOf X.obj.germRep ⟶ germOf Z =>
    conjugation.subsetHomeo X.obj.germRep (conjugation.subsetHomeo Y (point u x))) k
  have hg (y : Y.carrier) : conjugation.subsetHomeo Y (point g y) = y := hf (D.bar.obj X) y
  have ha (a : X.obj.germRep.carrier) : conjugation.subsetHomeo X.obj.germRep (point f a) = a := hf X a
  erw [point_comp t (f ≫ conjugation.germBar.map f), point_comp f (conjugation.germBar.map f),
    point_comp f g, conjugation.bar_point f, hg, ha, ha] at e
  exact e.trans (ha x)

end Wormholes.Source.HermitianChoice
