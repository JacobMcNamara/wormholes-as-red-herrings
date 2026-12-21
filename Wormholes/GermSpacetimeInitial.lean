module

public import Wormholes.GermSpacetimeClosedUnderGluing
public import Wormholes.GermSpacetimeFamily
public import Wormholes.SpatialGluingEmpty
public import Wormholes.SpatialBordismIsoClasses
public import Mathlib.Topology.Clopen

/-!
# Closed 𝓧-manifolds as bordisms ∅ → ∅

With both boundaries empty the condition on a compact region is
that its frontier be empty. The resulting bordism depends only on
its 𝓧-isomorphism class. The empty region gives the empty bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Set CategoryTheory
open scoped Manifold
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

open StructuredRegion Outward Outward.ComponentMaps
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action} {U V : StructuredRegion action}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).region.carrier}
  {hermitianData : Boundary.HermitianData N} {forgetArrow : ForgetArrowOfTime hermitianData Φ}

theorem componentImages_empty (a : ComponentMaps Φ (Boundary.empty.{z} N) U) : componentImages a = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun _ hx => ?_
  obtain ⟨i,_⟩ := Set.mem_iUnion.mp hx
  exact PEmpty.elim i

theorem embedded_empty (a : ComponentMaps Φ (Boundary.empty.{z} N) U) : Embedded a :=
  ⟨fun i => PEmpty.elim i, fun ⦃i⦄ => PEmpty.elim i⟩

theorem identifiesEmptyBoundary_iff (a b : ComponentMaps Φ (Boundary.empty.{z} N) U) :
    IdentifiesBoundary boundaryModel σ a b ↔ frontier U.region.carrier = ∅ := by
  constructor
  · intro h
    rw [h.boundary, componentImages_empty, componentImages_empty, union_empty]
  · intro h
    refine ⟨?_, embedded_empty a, embedded_empty b, fun i => PEmpty.elim i,
      fun i => PEmpty.elim i, ?_, ?_⟩
    · intro x hx
      rw [h] at hx
      exact (notMem_empty x hx).elim
    · rw [componentImages_empty]
      exact disjoint_bot_left
    · rw [h, componentImages_empty, componentImages_empty, union_empty]

theorem IdentifiesBoundary.closed_clopen {a b : ComponentMaps Φ (Boundary.empty.{z} N) U}
    (h : IdentifiesBoundary boundaryModel σ a b) :
    IsClopen U.region.carrier :=
  isClopen_iff_frontier_eq_empty.mpr ((identifiesEmptyBoundary_iff a b).mp h)

variable (o : RespectsArrowOfTime forgetArrow σ)

include o in
theorem closed_representative
    (x : BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData (Boundary.empty.{z} N)
      (Boundary.empty N)) :
    ∃ U : StructuredRegion action, (outgoingRegions boundaryModel σ).realization.Represents forgetArrow x
      (nil Φ U) (nil Φ U) ∧
      frontier U.region.carrier = ∅ ∧ IsClopen U.region.carrier := by
  obtain ⟨U,a,b,hx,h⟩ := exists_boundaryIdentifications o x
  have ha : a = nil Φ U := funext fun i => PEmpty.elim i
  have hb : b = nil Φ U := funext fun i => PEmpty.elim i
  rw [ha,hb] at hx
  exact ⟨U,hx,(identifiesEmptyBoundary_iff a b).mp h,h.closed_clopen⟩

include o in
/-- The carrier stays clopen under every change of representative of a closed bordism. -/
theorem isClopen_of_represents_closed
    {x : BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData (Boundary.empty.{z} N)
      (Boundary.empty N)}
    (hx : (outgoingRegions boundaryModel σ).realization.Represents forgetArrow x (nil Φ U) (nil Φ U)) :
    IsClopen U.region.carrier := by
  obtain ⟨V,hv,_,hV⟩ := closed_representative o x
  obtain ⟨i,_⟩ := hx.compare hv
  rcases U.region.carrier.eq_empty_or_nonempty with hu | hu
  · rw [hu]
    exact isClopen_empty
  obtain ⟨p,_⟩ := Region.present_iso ((StructuredRegion.forget action).mapIso i) hu
  have he : p.partialHomeomorph.symm '' V.region.carrier = U.region.carrier := by
    refine Subset.antisymm p.back.image_subset ?_
    exact fun x h => ⟨p.partialHomeomorph x, p.maps h, p.partialHomeomorph.left_inv (p.source h)⟩
  refine ⟨U.region.compact.isClosed, ?_⟩
  rw [← he]
  exact p.partialHomeomorph.symm.isOpen_image_of_subset_source hV.isOpen p.target

include o in
theorem represents_closed (boundaryModel : Set ModelSpace) (U : StructuredRegion action)
    (h : frontier U.region.carrier = ∅) :
    ∃! x : BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData (Boundary.empty.{z} N)
      (Boundary.empty N),
      (outgoingRegions boundaryModel σ).realization.Represents forgetArrow x (nil Φ U) (nil Φ U) := by
  obtain ⟨x,hx⟩ := represents_of_identifiesBoundary o (boundaryModel := boundaryModel)
    ((identifiesEmptyBoundary_iff (nil.{z} Φ U) (nil Φ U)).mpr h)
  exact ⟨x,hx,fun _ hy => hy.eq hx⟩

/-- The class of a compact boundaryless carrier with its chosen 𝓧-structure germ. -/
def closedBordism (boundaryModel : Set ModelSpace) (U : StructuredRegion action)
    (h : frontier U.region.carrier = ∅) :
    BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData (Boundary.empty.{z} N)
      (Boundary.empty N) :=
  (represents_closed o boundaryModel U h).exists.choose

theorem closedBordism_rep (boundaryModel : Set ModelSpace) (U : StructuredRegion action)
    (h : frontier U.region.carrier = ∅) :
    (outgoingRegions boundaryModel σ).realization.Represents forgetArrow (closedBordism.{u,v,h,w,z} o
      boundaryModel U h) (nil Φ U) (nil Φ U) :=
  (represents_closed o boundaryModel U h).exists.choose_spec

theorem closedBordism_eq_iff (boundaryModel : Set ModelSpace) (hu : frontier U.region.carrier = ∅)
    (hv : frontier V.region.carrier = ∅) :
    closedBordism.{u,v,h,w,z} o boundaryModel U hu = closedBordism o boundaryModel V hv ↔ Nonempty (U ≅ V) := by
  rw [(closedBordism_rep o boundaryModel U hu).eq_iff (closedBordism_rep o boundaryModel V hv)]
  exact ⟨fun ⟨i,_⟩ => ⟨i⟩, fun ⟨i⟩ => ⟨i,post_nil _,post_nil _⟩⟩

/-- The isomorphism class of the closed bordism determined by a germ of
an 𝓧-structure along a compact K with empty frontier. -/
def closedBordismOfStructure (boundaryModel : Set ModelSpace) {X : Spacetime.{u} smoothModel} {K : Set X.space}
    (hk : IsCompact K)
    (hf : frontier K = ∅) (φ : SectionGerm (sheaves X) K) :
    BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData (Boundary.empty.{z} N)
      (Boundary.empty N) :=
  closedBordism o boundaryModel (StructuredRegion.piece action hk φ) hf

/-- On a fixed carrier, equality is precisely the orbit relation under pullback. -/
theorem closedBordismOfStructure_eq_iff (boundaryModel : Set ModelSpace) {X : Spacetime.{u} smoothModel}
    {K : Set X.space}
    (hk : IsCompact K) (hf : frontier K = ∅) (φ ψ : SectionGerm (sheaves X) K) :
    closedBordismOfStructure.{u,v,h,w,z} o boundaryModel hk hf φ = closedBordismOfStructure o boundaryModel
      hk hf ψ ↔
      ∃ i : Region.piece (rule smoothModel) (i := X) K hk ≅ Region.piece (rule smoothModel) (i := X) K hk,
        action.pull i.hom ψ = φ := by
  refine (closedBordism_eq_iff o boundaryModel (U := StructuredRegion.piece action hk φ)
    (V := StructuredRegion.piece action hk ψ) hf hf).trans ?_
  constructor
  · rintro ⟨i⟩
    exact ⟨(StructuredRegion.forget action).mapIso i, i.hom.property⟩
  · rintro ⟨i,hi⟩
    exact ⟨StructuredRegion.iso i hi⟩

include o in
theorem initial_empty (boundaryModel : Set ModelSpace) :
    ∃ x, (outgoingRegions.{u,v,h,w,z} boundaryModel σ).realization.InitialEmpty forgetArrow x := by
  have hf : frontier (emptyStructuredRegion action).region.carrier = ∅ := frontier_empty
  exact ⟨closedBordism o boundaryModel (emptyStructuredRegion action) hf, emptyStructuredRegion action,
    closedBordism_rep o boundaryModel (emptyStructuredRegion action) hf, StructuredRegion.initial _ rfl⟩

end Wormholes.Spatial.Germ.Spacetime
