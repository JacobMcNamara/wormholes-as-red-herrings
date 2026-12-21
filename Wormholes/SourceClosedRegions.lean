module

public import Wormholes.SourceRegionWithBoundary
public import Wormholes.SourceGermFullSum

/-!
# Regions with empty boundary and the closed 𝓧-isomorphism classes

For the empty boundary the boundary identification is unique. Every compact region with
this boundary has open subset, so the region classes recover exactly
the classes of closed 𝓧-manifolds. Gluing is disjoint union under this identification.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.RegionWithBoundaryMap

open CategoryTheory Set

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  (S : sources.GermRep) (hS : S.carrier = ∅)

include hS in
theorem spatialImage_of_empty {X : sources.GermRep}
    (f : (germs sources).obj S ⟶ (germs sources).obj X) : spatialImage f = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨x,_⟩
  exact (eq_empty_iff_forall_notMem.mp hS x.val) x.property

/-- Regard the whole 𝓧-manifold as a compact region. -/
def whole (m : sources.ClosedXManifold) : RegionWithBoundaryMap S where
  region := (wholeManifold sources).obj (sources.underlying m)
  compact := fullGerm_compact m
  boundaryMap := (empty_initial S hS).to _
  injective := by
    intro x
    have h := (eq_empty_iff_forall_notMem.mp hS x.val) x.property
    exact h.elim
  boundary := (spatialImage_of_empty S hS _).trans frontier_univ.symm

theorem whole_eq (m n : sources.ClosedXManifold) :
    (whole S hS m).ofRegion = (whole S hS n).ofRegion ↔
      sources.classOf m.1 m.2 = sources.classOf n.1 n.2 := by
  rw [ofRegion_eq, classOf_eq_iff_germ]
  exact ⟨fun ⟨e,_⟩ => ⟨e⟩, fun ⟨e⟩ => ⟨e,(empty_initial S hS).hom_ext _ _⟩⟩

def withEmptyBoundary : sources.ClosedIsoClass → Class S :=
  Quotient.lift (s := sources.related) (fun m => (whole S hS m).ofRegion)
    (fun m n h => (whole_eq S hS m n).mpr (Quotient.sound h))

theorem withEmptyBoundary_bijective : Function.Bijective (withEmptyBoundary S hS) := by
  constructor
  · intro c d h
    obtain ⟨m,rfl⟩ := sources.exists_presentation c
    obtain ⟨n,rfl⟩ := sources.exists_presentation d
    exact (whole_eq S hS m n).mp h
  · intro c
    obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := same S) c
    have ho : IsOpen x.region.carrier :=
      (isClopen_iff_frontier_eq_empty.mpr
        (x.boundary.symm.trans (spatialImage_of_empty S hS x.boundaryMap))).isOpen
    obtain ⟨m,⟨e⟩⟩ := closed_presentation x.compact ho
    exact ⟨sources.classOf m.1 m.2, (ofRegion_eq (x := whole S hS m) (y := x)).mpr
      ⟨e.symm,(empty_initial S hS).hom_ext _ _⟩⟩

def emptyEquiv : Class S ≃ sources.ClosedIsoClass :=
  (Equiv.ofBijective _ (withEmptyBoundary_bijective S hS)).symm

theorem emptyEquiv_whole (m : sources.ClosedXManifold) :
    emptyEquiv S hS (whole S hS m).ofRegion = sources.classOf m.1 m.2 :=
  (emptyEquiv S hS).apply_symm_apply (sources.classOf m.1 m.2)

/-- In particular every pair of classes is compatible at the empty boundary. -/
theorem glues_mul (closedClass₁ closedClass₂ : sources.ClosedIsoClass) :
    ((emptyEquiv S hS).symm closedClass₁).Glues ((emptyEquiv S hS).symm closedClass₂)
      (closedClass₁ * closedClass₂) := by
  obtain ⟨m,rfl⟩ := sources.exists_presentation closedClass₁
  obtain ⟨n,rfl⟩ := sources.exists_presentation closedClass₂
  change (whole S hS m).Glues (whole S hS n) _
  exact ⟨_,_,_,gluedRegions_empty _ _ hS (fullGerm_compact m) (fullGerm_compact n),
    sources.sumPresentation m n, ⟨(germs sources).mapIso (eqToIso (sum_wholeManifold _ _))⟩,rfl⟩

end Wormholes.Source.SmoothStack.GermRep.RegionWithBoundaryMap
