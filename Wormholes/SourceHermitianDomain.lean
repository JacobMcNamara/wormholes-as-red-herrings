module

public import Wormholes.SourceHermitianSlice
public import Wormholes.SourceSliceDomain

/-!
# Forgetting the Hermitian structure on B

The underlying spatial 𝓧-manifold still has its germ of spacetime
and arrow of time. `underlyingSlices` retains every 𝓧-isomorphism
of the admitted slices (§3.1). The objects over B are pairs (B,ρ_B).

Between two given pairs, `lift_unitary_iff` tests preservation of the
Hermitian structures (§3.2). If only ρ_B is fixed, `lift_xIso` gives
the unique transported target structure. In particular an automorphism
of the underlying 𝓧-manifold can change ρ_B.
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


variable (D : OnSlices conjugation boundaryModel)

/-- Forget ρ_B and retain all 𝓧-isomorphisms between the resulting slices. -/
def underlyingSlices : Slice.Domain conjugation boundaryModel where
  allowed s := ∃ r, D.allowed s r
  bar_mem := by
    rintro s ⟨r,h⟩
    let X : D.Object := ⟨s,r,h⟩
    exact ⟨_,(D.bar.obj X).allowed⟩
  reverseArrowOfTime_mem := by
    rintro s ⟨r,h⟩
    let X : D.Object := ⟨s,r,h⟩
    have he : (D.reverseArrowOfTime.obj X).obj = s.reverse := Functor.congr_obj D.reverseArrowOfTime_inclusion X
    rw [← he]
    exact ⟨_,(D.reverseArrowOfTime.obj X).allowed⟩

def forgetHermitian : D.Object ⥤ D.underlyingSlices.AdmissibleSlice :=
  D.underlyingSlices.allowed.lift D.inclusion (fun X => ⟨X.rho,X.allowed⟩)

theorem forgetHermitian_inclusion : D.forgetHermitian ⋙ D.underlyingSlices.inclusion = D.inclusion := rfl

theorem forgetHermitian_surjective : Function.Surjective D.forgetHermitian.obj := by
  rintro ⟨s,h⟩
  obtain ⟨r,hr⟩ := h
  exact ⟨⟨s,r,hr⟩,rfl⟩

theorem lift_unitary_iff (X Y : D.Object) (u : D.forgetHermitian.obj X ⟶ D.forgetHermitian.obj Y) :
    (∃ f : X ⟶ Y, D.forgetHermitian.map f = u) ↔
      u.hom ≫ Y.rho = X.rho ≫ (conjugation.sliceBar boundaryModel ⋙ Slice.reverseArrowOfTime sources
        boundaryModel).map u.hom := by
  constructor
  · rintro ⟨f,rfl⟩
    exact f.square
  · exact fun h => ⟨⟨u.hom,h⟩,rfl⟩

theorem lift_xIso (X : D.Object) (Y : D.underlyingSlices.AdmissibleSlice) (u : D.forgetHermitian.obj X ⟶ Y) :
    ∃! s : Y.obj ⟶ (conjugation.barSlice Y.obj).reverse,
      ∃ h : D.allowed Y.obj s,
        ∃ f : X ⟶ (⟨Y.obj,s,h⟩ : D.Object), D.forgetHermitian.map f = u := by
  obtain ⟨r,⟨hr,he⟩,hu⟩ := HermitianObject.unique_transport D.transport X u.hom
  refine ⟨r,⟨hr,⟨u.hom,he⟩,rfl⟩,?_⟩
  rintro s ⟨hs,f,rfl⟩
  exact hu s ⟨hs,f.square⟩

/-- Both objects and maps in this projection are the geometric ones. -/
theorem forgetHermitian_faithful : D.forgetHermitian.Faithful where
  map_injective h := D.inclusion.map_injective (congrArg D.underlyingSlices.inclusion.map h)

end Wormholes.Source.HermitianChoice
