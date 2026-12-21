module

public import Wormholes.SourceShortCylinder
public import Wormholes.SourceWindowEnds

/-!
# Reflection and conjugation of short intervals

The neighborhoods witnessing equivariance are chosen separately.
Compactness is only used to shrink time near each connected spatial manifold.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace} {X Y : Slice sources boundaryModel} {s t : ℝ}
open Set LocalTimeTranslations

local notation "germOf" => Functor.obj (germs sources)

open Filter
open scoped Topology

namespace TranslationCollar
variable {d : X.TranslationCollar} {d' : Y.TranslationCollar} {conjugation : sources.Conjugation}

theorem small (d : X.TranslationCollar) : ∀ᶠ t in 𝓝[>] (0 : ℝ), d.action.Short t := by
  let _ := isCompact_iff_compactSpace.mp X.compact
  obtain ⟨ε,hε,h⟩ := d.action.short_exists
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨ε,hε,fun _ ht => h _ ht.1 ht.2⟩

theorem transport_end (e : germOf X.germRep ≅ conjugation.germBar.obj (germOf Y.germRep))
    {Z Z' : sources.GermRep} (p : germOf d.zeroSlice ⟶ germOf Z) (q : germOf d'.zeroSlice ⟶ germOf Z')
    (j : germOf Z ≅ conjugation.germBar.obj (germOf Z'))
    (h : p ≫ j.hom = (d.inCharts d' conjugation e).hom ≫ conjugation.germBar.map q) :
    (d.identifyZeroSlice.hom ≫ p) ≫ j.hom = e.hom ≫ conjugation.germBar.map (d'.identifyZeroSlice.hom ≫ q) := by
  rw [Category.assoc,h,← Category.assoc,identifyZeroSlice_inCharts,Category.assoc,conjugation.germBar.map_comp]

theorem reverses {e : germOf X.germRep ≅ conjugation.germBar.obj (germOf X.germRep)}
    (he : d.Equivariant d conjugation (-(AddMonoidHom.id ℝ)) e) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : d.action.Short t, (shortCylinder h).Reverses conjugation e := by
  let _ := isCompact_iff_compactSpace.mp X.compact
  obtain ⟨Z,l,r,hl,hr,hp⟩ := he
  let W : Window d.action d.action conjugation (-(AddMonoidHom.id ℝ)) (d.inCharts d conjugation e) :=
    ⟨Z,l,r,hl,hr,hp⟩
  obtain ⟨ε,hε,hw⟩ := W.covers_small
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨ε,hε,fun t ht h => ?_⟩
  obtain ⟨j,hj,hk⟩ := W.opposite_ends (hw t ht.1 ht.2) h h
  exact ⟨j,transport_end (d := d) (d' := d) e (start h) (finish h) j hj,
    transport_end (d := d) (d' := d) e (finish h) (start h) j hk⟩

theorem conjugates {e : germOf X.germRep ≅ conjugation.germBar.obj (germOf Y.germRep)}
    (he : d.Equivariant d' conjugation (AddMonoidHom.id ℝ) e) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (h : d.action.Short t) (k : d'.action.Short t),
      (shortCylinder h).Conjugates (shortCylinder k) conjugation e := by
  let _ := isCompact_iff_compactSpace.mp X.compact
  obtain ⟨Z,l,r,hl,hr,hp⟩ := he
  let W : Window d.action d'.action conjugation (AddMonoidHom.id ℝ) (d.inCharts d' conjugation e) :=
    ⟨Z,l,r,hl,hr,hp⟩
  obtain ⟨ε,hε,hw⟩ := W.covers_small
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨ε,hε,fun t ht h k => ?_⟩
  obtain ⟨j,hj,hk⟩ := W.same_ends (hw t ht.1 ht.2) h k
  exact ⟨j,transport_end (d := d) (d' := d') e (start h) (start k) j hj,
    transport_end (d := d) (d' := d') e (finish h) (finish k) j hk⟩

end TranslationCollar
end Wormholes.Source.SmoothStack.GermRep.Slice
