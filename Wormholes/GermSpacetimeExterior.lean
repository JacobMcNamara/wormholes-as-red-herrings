module

public import Wormholes.GermSpacetimeBoundaryIdentifications

/-!
# The boundary identifications on the components left after gluing

The two regions intersect only on the common boundary. Thus
no points in the remaining components are identified. Their
germs and the incoming and outgoing conditions are preserved
by the two inclusions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open StructuredRegion Outward Outward.ComponentMaps
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {A B C : Boundary.{z} N} {U V W : StructuredRegion action}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).region.carrier}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B U} {c : ComponentMaps Φ B V} {d : ComponentMaps Φ C V}
variable (q : FamilySum (fun i => Φ.obj (B.piece i))) {l : U ⟶ W} {r : V ⟶ W}


theorem IdentifiesBoundary.exterior (h : IdentifiesBoundary boundaryModel σ a b)
    (k : IdentifiesBoundary boundaryModel σ c d)
    (e : Result (q.desc b) (q.desc c) l r) :
    IdentifiesBoundary boundaryModel σ (post Φ a l) (post Φ d r) where
  regular := e.regular h.regular k.regular
  incomingEmbedded := h.incomingEmbedded.post e.inj_left
  outgoingEmbedded := k.outgoingEmbedded.post e.inj_right
  incoming i := by
    apply (h.incoming i).exterior e.exterior_left
    rw [q.image_desc]
    exact h.separate.mono_left (image_componentImages a i)
  outgoing i := by
    apply (k.outgoing i).exterior e.exterior_right
    rw [q.image_desc]
    exact k.separate.symm.mono_left (image_componentImages d i)
  separate := by
    rw [componentImages_post,componentImages_post]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,_,he⟩
    have hb := (e.overlap x y (Subtype.ext he.symm)).1
    rw [q.image_desc] at hb
    exact disjoint_left.mp h.separate hx hb
  boundary := by
    rw [e.boundary,componentImages_post,componentImages_post,q.image_desc,q.image_desc]
    change Region.direct _ (_ \ componentImages b) ∪ Region.direct _ (_ \ componentImages c) = _
    rw [h.incoming_eq,k.outgoing_eq]

end Wormholes.Spatial.Germ.Spacetime
