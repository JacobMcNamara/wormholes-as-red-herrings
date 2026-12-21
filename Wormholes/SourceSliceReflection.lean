module

public import Wormholes.SourceSliceDomain
public import Wormholes.SourceSliceTwist
public import Wormholes.SourceHermitianIdentities

/-!
# A special case in which every spatial 𝓧-isomorphism is unitary

Suppose we can choose ρ_B : B ⟶ B̄^∨ naturally for *all* spatial
𝓧-isomorphisms of the allowed slices. Applying naturality to ρ_B
itself identifies ρ_{B̄^∨} with the conjugate of ρ_B on the germ of
spacetime. Thus ρ_{B̄^∨} ∘ ρ_B = id_B iff the reflection squares to
the identity on that germ, including its 𝓧-structure. Fixing the
points of B does not imply this.

Theorem 1.1 permits different Hermitian structures on the same B.
There we transport the structure along an 𝓧-isomorphism and use
unitary isomorphisms between the resulting pairs. See
`SourceHermitianDomain` and `SourceHermitianSlice`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice.Domain

open CategoryTheory Wormholes.Spatial
universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {conjugation : sources.Conjugation}
    {boundaryModel : Set ModelSpace}

/-- A natural choice of isomorphism B ⟶ B̄^∨ between spatial
𝓧-manifolds. Its action on points of B and its square on the
germ of spacetime are separate conditions. -/
structure Reflection (D : Domain conjugation boundaryModel) where
  change : ∀ X : D.AdmissibleSlice, X.obj ⟶ (conjugation.barSlice X.obj).reverse
  natural : ∀ (X Y : D.AdmissibleSlice) (f : X.obj ⟶ Y.obj),
    f ≫ change Y = change X ≫ (conjugation.sliceBar boundaryModel ⋙ Slice.reverseArrowOfTime sources
      boundaryModel).map f

namespace Reflection
variable {D : Domain conjugation boundaryModel} (R : D.Reflection)

local notation "germOf" => Functor.obj (germs sources)

/-- Forget the arrow of time, retaining the 𝓧-isomorphism of germs. -/
def germ (X : D.AdmissibleSlice) : germOf X.obj.germRep ≅ conjugation.germBar.obj (germOf X.obj.germRep) :=
  (R.change X).iso

def InvolutiveAt (X : D.AdmissibleSlice) : Prop :=
  (R.germ X).hom ≫ conjugation.germBar.map (R.germ X).hom =
    eqToHom (Functor.congr_obj conjugation.germBar_square (germOf X.obj.germRep)).symm

def Involutive : Prop := ∀ X : D.AdmissibleSlice, R.InvolutiveAt X

def rhoApp (X : D.AdmissibleSlice) : X ⟶ D.reverseArrowOfTime.obj (D.bar.obj X) :=
  ObjectProperty.homMk (R.change X)

def rho : 𝟭 D.AdmissibleSlice ≅ D.bar ⋙ D.reverseArrowOfTime :=
  NatIso.ofComponents (fun X => asIso (R.rhoApp X))
    (fun {X Y} f => D.allowed.hom_ext (R.natural X Y f.hom))

def data : Boundary.HermitianData D.AdmissibleSlice :=
  Boundary.HermitianData.ofRho D.bar D.reverseArrowOfTime D.bar_sq D.reverseArrowOfTime_sq R.rho

theorem eb : R.data.bar ⋙ D.inclusion = D.inclusion ⋙ conjugation.sliceBar boundaryModel := rfl

theorem et : R.data.reverseArrowOfTime ⋙ D.inclusion = D.inclusion ⋙ Slice.reverseArrowOfTime sources
    boundaryModel := rfl

/-- On germs of spacetime, ρ_{B̄^∨} is the conjugate of ρ_B by
naturality applied to ρ_B. This proves the criterion for ρ_{B̄^∨} ∘ ρ_B = id_B. -/
theorem doubleRho_iff : R.data.DoubleRhoIsIdentity D.comm ↔ R.Involutive := by
  let F := D.inclusion ⋙ Slice.forget sources boundaryModel
  refine forall_congr' fun X => ?_
  rw [← R.data.at_rho X, ← F.map_injective.eq_iff, Functor.map_comp,
    Functor.map_comp, eqToHom_map, eqToHom_map]
  change ((R.germ X).hom ≫ conjugation.germBar.map (R.germ X).hom) ≫ 𝟙 _ = _ ↔ _
  rw [Category.comp_id]
  rfl

theorem hermitianLaws_iff : R.data.HermitianLaws ↔ R.Involutive :=
  ⟨fun h => R.doubleRho_iff.mp h.doubleRho_id, fun h => R.data.hermitianLaws_of_doubleRho D.comm
    (R.doubleRho_iff.mpr h)⟩

theorem hermitianLaws (h : R.Involutive) : R.data.HermitianLaws :=
  R.hermitianLaws_iff.mpr h

end Reflection
end Wormholes.Source.SmoothStack.GermRep.Slice.Domain
