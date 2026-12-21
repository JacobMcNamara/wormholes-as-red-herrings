module

public import Wormholes.GermRegionEtale
public import Wormholes.GermPatchGerm
public import Wormholes.GermXStructure

/-!
# Source preservation on the local diffeomorphism site

The germ pullback condition is equivalent to equality of sections after
shrinking the source patch. For an invertible germ this patch can be taken
inside the domain of the given smooth representative.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open CategoryTheory Filter TopologicalSpace
open scoped Topology

universe v u w

variable {D : Type v} {X : D → Type u} [∀ i, TopologicalSpace (X i)]
  {sheaves : StructureSheaves.{v,u,w} X}

namespace Pullbacks

open SectionGerm

variable {admissibility : Rule X} {A B : Region admissibility}

/-- Test preservation on representatives, with an arbitrary prescribed upper
bound on the source neighborhood. -/
theorem onGerm_eq_iff_patch (pullbacks : Pullbacks admissibility sheaves) (p : Region.Rep A B)
    (s : Rep (sheaves A.index) A.carrier) (t : Rep (sheaves B.index) B.carrier)
    {V : Opens (X A.index)} (hV : A.carrier ⊆ V) :
    pullbacks.onGerm (Region.mk p) (SectionGerm.mk t) = SectionGerm.mk s ↔
      ∃ U : Opens (X A.index), A.carrier ⊆ U ∧ U ≤ V ∧
        ∃ (i : U ≤ s.domain) (k : Patch admissibility U t.domain p.run),
          pullbacks.pull k t.value = res (sheaves A.index) i s.value := by
  constructor
  · intro he
    obtain ⟨W,hW,k⟩ := p.exists_patch t.domain t.contains
    rw [pullbacks.onGerm_at p t hW k] at he
    obtain ⟨Z,hZ,i,j,he⟩ := SectionGerm.mk_eq.mp he
    change res _ i (pullbacks.pull k t.value) = res _ j s.value at he
    have l : Z ⊓ V ≤ Z := inf_le_left
    refine ⟨Z ⊓ V,fun _ hx => ⟨hZ hx,hV hx⟩,inf_le_right,l.trans j,k.shrink (l.trans i),?_⟩
    exact (pullbacks.shrink k (l.trans i) t.value).symm.trans (Rep.agree_smaller he l)
  · rintro ⟨U,hU,_,i,k,he⟩
    rw [pullbacks.onGerm_at p t hU k]
    refine SectionGerm.mk_eq.mpr ⟨U,hU,le_rfl,i,?_⟩
    exact (res_self (pullbacks.pull k t.value)).trans he

end Pullbacks

namespace StructuredRegion

variable {VectorSpace ModelSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
    [∀ i, ChartedSpace ModelSpace (X i)]
  {pullbacks : Pullbacks (Rule.etale smoothModel X) sheaves} {A B : StructuredRegion pullbacks.action}

def ofEtale (p : Map A.region.carrier B.region.carrier) (hp : Map.Smooth smoothModel smoothModel p)
    (h : pullbacks.action.pull (Region.ofEtale (A := A.region) (B := B.region) p hp).hom B.xStructure =
      A.xStructure) : A ≅ B :=
  iso (Region.ofEtale p hp) h

theorem etale_present_iso (i : A ≅ B) (hne : A.region.carrier.Nonempty) :
    ∃ p : Map A.region.carrier B.region.carrier, ∃ hp : Map.Smooth smoothModel smoothModel p,
      ∃ h : pullbacks.action.pull (Region.ofEtale (A := A.region) (B := B.region) p hp).hom B.xStructure =
        A.xStructure, ofEtale p hp h = i := by
  obtain ⟨p,hp,he,_⟩ := Region.etale_present_iso ((forget pullbacks.action).mapIso i) hne
  change (Region.ofEtale (A := A.region) (B := B.region) p hp).hom = i.hom.val at he
  exact ⟨p,hp,by rw [he]; exact i.hom.property,Iso.ext (hom_ext he)⟩

theorem ofEtale_eq_iff {p q : Map A.region.carrier B.region.carrier}
    (hp : Map.Smooth smoothModel smoothModel p) (hq : Map.Smooth smoothModel smoothModel q)
    (h : pullbacks.action.pull (Region.ofEtale (A := A.region) (B := B.region) p hp).hom B.xStructure =
      A.xStructure)
    (k : pullbacks.action.pull (Region.ofEtale (A := A.region) (B := B.region) q hq).hom B.xStructure =
      A.xStructure) :
    ofEtale p hp h = ofEtale q hq k ↔ p.EquivOn q := by
  constructor
  · intro he x hx
    have he' := congrArg (fun i : A ≅ B => i.hom.val) he
    change Region.mk (Region.Rep.ofMap _ p.maps hp.etale_forward) =
      Region.mk (Region.Rep.ofMap _ q.maps hq.etale_forward) at he'
    filter_upwards [Region.mk_eq.mp he' x hx] with y hy
    exact Option.some.inj hy
  · intro he
    apply Iso.ext
    apply hom_ext
    change Region.mk (Region.Rep.ofMap _ p.maps hp.etale_forward) =
      Region.mk (Region.Rep.ofMap _ q.maps hq.etale_forward)
    apply Region.mk_eq.mpr
    intro x hx
    filter_upwards [he x hx] with y hy
    exact congrArg some hy

theorem etale_preserves_iff (p : Map A.region.carrier B.region.carrier)
    (hp : Map.Smooth smoothModel smoothModel p)
    (s : SectionGerm.Rep (sheaves A.region.index) A.region.carrier)
    (t : SectionGerm.Rep (sheaves B.region.index) B.region.carrier)
    (hs : SectionGerm.mk s = A.xStructure) (ht : SectionGerm.mk t = B.xStructure) :
    pullbacks.action.pull (Region.ofEtale (A := A.region) (B := B.region) p hp).hom B.xStructure = A.xStructure ↔
      ∃ U : Opens (X A.region.index), A.region.carrier ⊆ U ∧ (U : Set _) ⊆ p.partialHomeomorph.source ∧
        ∃ (i : U ≤ s.domain) (k : Patch (Rule.etale smoothModel X) U t.domain (some ∘ p.partialHomeomorph)),
          pullbacks.pull k t.value = SectionGerm.res (sheaves A.region.index) i s.value := by
  rw [← hs, ← ht]
  exact pullbacks.onGerm_eq_iff_patch (A := A.region) (B := B.region)
    (Region.Rep.ofMap p.partialHomeomorph p.maps hp.etale_forward) s t
    (V := ⟨p.partialHomeomorph.source,p.partialHomeomorph.open_source⟩) p.source

end StructuredRegion

end Wormholes.Spatial.Germ
