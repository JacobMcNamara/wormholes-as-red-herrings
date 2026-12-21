module

public import Wormholes.GermXStructureCover
public import Wormholes.GermTimeTranslationGerm
public import Wormholes.GermCylinderSemigroup
public import Wormholes.SpatialOutgoingBoundaryIdentifications

/-!
# Cylinders determined by a germ with time translation symmetry

For a given collection of bordisms we spell out what it means for
each C_B(t), t > 0, to have a representative in the collection. If the
maps from the components cover the spatial manifold, the semigroup
law follows by gluing. This includes the empty manifold.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TranslationInvariantStructure

open Filter
open scoped Topology

open CategoryTheory Set Cylinder SectionGerm
open scoped Manifold ContDiff

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {pullbacks : Pullbacks admissibility sheaves}
    {i : D}
  {B : Type b} [TopologicalSpace B]
  {C : TimeCoordinates admissibility i B}
  (T : TranslationInvariantStructure pullbacks C) [CompactSpace B]
  {s t : ℝ}

open Outward Outward.ComponentMaps
universe j
variable {L M : Type*} [Groupoid L] [Groupoid M]
  {U : M ⥤ Boundary.{j} L} {Φ : L ⥤ StructuredRegion pullbacks.action} {hermitianData : Boundary.HermitianData L}
  {regionData : Realization U Φ} {forgetArrow : ForgetArrowOfTime hermitianData Φ} {A : Boundary.{j} L}
  {a : ComponentMaps Φ A T.zeroSlice}


theorem zeroSlice_xStructure : T.zeroSlice.xStructure = T.germ := rfl

def ofLocal {z : SectionGerm (sheaves i) (C.slice 0)} (h : Local pullbacks C z) :
    TranslationInvariantStructure pullbacks C :=
  (equivalence pullbacks C).symm ⟨z,h⟩

theorem ofLocal_germ {z : SectionGerm (sheaves i) (C.slice 0)} (h : Local pullbacks C z) :
    (ofLocal h).germ = z := h.extension.exists.choose_spec

theorem ofLocal_zeroSlice {z : SectionGerm (sheaves i) (C.slice 0)} (h : Local pullbacks C z) :
    (ofLocal h).zeroSlice = StructuredRegion.piece pullbacks.action (C.compact_slice 0) z :=
  congrArg (StructuredRegion.piece pullbacks.action (C.compact_slice 0)) (ofLocal_germ h)

theorem hasCylinders_iff {I : Type*} (Q : OutgoingRegions.{j} Φ I) (forgetArrow :
    ForgetArrowOfTime hermitianData Φ)
    (a : ComponentMaps Φ A T.zeroSlice) :
    T.HasCylinders Q.realization forgetArrow a ↔
      ∀ t : ℝ, ∀ ht : 0 < t, ∃ l : I, ∃ p : A.sum (hermitianData.dual A) ⟶ Q.boundary l,
        ∃ k : Q.region l ≅ T.cylinderRegion t,
          post Φ (pull Φ p (Q.boundaryMaps l)) k.hom =
          Outward.ComponentMaps.join Φ (post Φ a (T.finish ht)) (forgetArrow.incoming (post Φ a
            (T.start ht))) := by
  constructor
  · intro h t ht
    obtain ⟨_,l,p,k,_,e⟩ := h t ht
    exact ⟨l.index,p,k,e⟩
  · intro h t ht
    obtain ⟨l,p,k,e⟩ := h t ht
    exact ⟨present (R := Q.restriction) (Q.item l) p,Q.item l,p,k,rfl,e⟩

theorem HasCylinders.append_of_cover [T2Space (Y i)] {T : TranslationInvariantStructure pullbacks C}
    {a : ComponentMaps Φ A T.zeroSlice} (d : T.HasCylinders regionData forgetArrow a)
      (h : regionData.ClosedUnderGluing forgetArrow)
    (ho : admissibility.LocallyOpen) (ha : StructuredRegion.Covers a) (hs : 0 < s) (ht : 0 < t) :
    d.cylinder (s+t) (add_pos hs ht) = h.compose (d.cylinder s hs) (d.cylinder t ht) :=
  d.append h (fun e => ha.detects ho e) hs ht

end Wormholes.Spatial.Germ.TranslationInvariantStructure
