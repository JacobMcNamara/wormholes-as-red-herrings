module

public import Wormholes.SourceGermSelfGluingCoequalizer
public import Wormholes.SourceGermComplementarySides
public import Wormholes.SourceGermInterior
public import Wormholes.SourceGermClopen

/-!
# The closed 𝓧-manifold obtained by identifying two boundaries of a region

If the ends account for the frontier and their chosen sides fill
a neighborhood, the subset in the coequalizer is open. Compactness
then gives an actual closed 𝓧-manifold. Its class is independent
of the representatives and of all choices made in constructing the quotient.

This closes the two supplied maps. The twist for the ordinary trace must
already be included in the specified boundary identification.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

theorem SelfGluingCoequalizer.open_carrier {f g : germOf S ⟶ germOf X} {m : germOf X ⟶ germOf T}
    (h : SelfGluingCoequalizer f g m) (fill : Fills f g)
    (ends : frontier X.carrier ⊆ spatialImage f ∪ spatialImage g) : IsOpen T.carrier := by
  have boundary_interior (z : S.carrier) : (point (f ≫ m) z).val ∈ interior T.carrier :=
    fill.interior h.agree z
  have inside (x : X.carrier) : (point m x).val ∈ interior T.carrier := by
    by_cases hi : x.val ∈ interior X.carrier
    · exact point_interior m x hi
    rcases ends ((mem_frontier_iff_notMem_interior x.property).mpr hi) with
      ⟨z,hz⟩ | ⟨z,hz⟩
    · have e : point f z = x := Subtype.ext hz
      rw [← e,← point_comp]
      exact boundary_interior z
    · have e : point g z = x := Subtype.ext hz
      rw [← e,← point_comp,← h.agree]
      exact boundary_interior z
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨x,he⟩ := h.onto ⟨t,ht⟩
  have h' := inside x
  rw [he] at h'
  exact mem_interior_iff_mem_nhds.mp h'

theorem SelfGluingCoequalizer.compare {f g : germOf S ⟶ germOf X} {m : germOf X ⟶ germOf T} {n : germOf X ⟶
    germOf Y}
    (h : SelfGluingCoequalizer f g m) (k : SelfGluingCoequalizer f g n) :
    ∃! e : germOf T ≅ germOf Y, m ≫ e.hom = n := by
  obtain ⟨a,ha,hu⟩ := h.universal n k.agree
  obtain ⟨b,hb,_⟩ := k.universal m h.agree
  have e : a ≫ b = 𝟙 _ := (h.universal m h.agree).unique
    (by rw [← Category.assoc,ha,hb]) (Category.comp_id _)
  have d : b ≫ a = 𝟙 _ := (k.universal n k.agree).unique
    (by rw [← Category.assoc,hb,ha]) (Category.comp_id _)
  exact ⟨⟨a,b,e,d⟩,ha,fun _ he => Iso.ext (hu _ he)⟩

/-- The 𝓧-isomorphism class has a representative isomorphic, as a germ of spacetime,
to a universal gluing of the original pair. -/
def ClosureClass (f g : germOf S ⟶ germOf X) (closedClass₁ : sources.ClosedIsoClass) : Prop :=
  ∃ (T : sources.GermRep) (m : germOf X ⟶ germOf T) (_ : SelfGluingCoequalizer f g m)
    (b : sources.ClosedXManifold),
    Nonempty (germOf T ≅ (fullGerm sources).obj (sources.underlying b)) ∧ sources.classOf b.1 b.2 = closedClass₁

theorem ClosureClass.unique {f g : germOf S ⟶ germOf X} {closedClass₁ closedClass₂ : sources.ClosedIsoClass}
    (h : ClosureClass f g closedClass₁) (k : ClosureClass f g closedClass₂) : closedClass₁ = closedClass₂ := by
  obtain ⟨R,m,hm,b,⟨e⟩,rfl⟩ := h
  obtain ⟨T,n,hn,a,⟨u⟩,rfl⟩ := k
  obtain ⟨v,_,_⟩ := hm.compare hn
  exact closed_class_unique (m := b) (n := a) e (v ≪≫ u)

theorem closure_unique [LocallyCompactSpace ModelSpace] (f g : germOf S ⟶ germOf X)
    (hs : IsCompact S.carrier) (hx : IsCompact X.carrier)
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g))
    (dis : Disjoint (Set.range (point f)) (Set.range (point g)))
    (meet : Meet f g) (fill : Fills f g)
    (ends : frontier X.carrier ⊆ spatialImage f ∪ spatialImage g) :
    ∃! c : sources.ClosedIsoClass, ClosureClass f g c := by
  obtain ⟨T,ht,m,hm⟩ := meet.selfGluingCoequalizer hs hx hf hg dis
  obtain ⟨b,hb⟩ := closed_presentation ht (hm.open_carrier fill ends)
  have h : ClosureClass f g (sources.classOf b.1 b.2) := ⟨T,m,hm,b,hb,rfl⟩
  exact ⟨_,h,fun _ e => e.unique h⟩

end Wormholes.Source.SmoothStack.GermRep
