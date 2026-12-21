module

public import Wormholes.SourceGermSplit
public import Wormholes.SourceGermSelfGluingPoints
public import Wormholes.SourceGermSumInj
public import Wormholes.SourceGermIntersectionSum
public import Wormholes.GermSelfGluingPushout

/-!
# Self-gluing for an ordinary stack

The map identifying two parts of the boundary is a coequalizer
in the category of germs. To prove the universal property, first
cut the region into two pieces. Then glue them both along the cut
and along the given boundary identification.

For general 𝓧 the proof of Theorem 1.1 uses `SelfGluing`. It
records agreement of the two maps of germs and specifies the
quotient on points. It does not require a coequalizer.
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
variable {C D B : sources.GermRep}

structure SelfGluingCoequalizer (f g : germOf D ⟶ germOf B) (m : germOf B ⟶ germOf T) : Prop where
  agree : f ≫ m = g ≫ m
  universal : ∀ {R : (shrink sources).Localization} (z : germOf B ⟶ R),
    f ≫ z = g ≫ z → ∃! w : germOf T ⟶ R, m ≫ w = z
  onto : Function.Surjective (point m)
  fibers : ∀ x y, point m x = point m y →
    x = y ∨ (∃ z, point f z = x ∧ point g z = y) ∨ (∃ z, point f z = y ∧ point g z = x)

def HasSelfGluingCoequalizer (f g : germOf D ⟶ germOf B) : Prop :=
  ∃ (T : sources.GermRep) (_ : IsCompact T.carrier) (m : germOf B ⟶ germOf T), SelfGluingCoequalizer f g m

theorem SelfGluingCoequalizer.point_eq_iff {f g : germOf D ⟶ germOf B} {m : germOf B ⟶ germOf T}
    (h : SelfGluingCoequalizer f g m)
    (x y : B.carrier) :
    point m x = point m y ↔
      x = y ∨ (∃ z, point f z = x ∧ point g z = y) ∨ (∃ z, point f z = y ∧ point g z = x) := by
  refine ⟨h.fibers x y,?_⟩
  rintro (rfl|⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩)
  · rfl
  · rw [← point_comp,← point_comp,h.agree]
  · rw [← point_comp,← point_comp,h.agree]

theorem selfGluingCoequalizer_of_pieces [LocallyCompactSpace ModelSpace]
    {a : germOf C ⟶ germOf X} {b : germOf C ⟶ germOf Y} {i : germOf X ⟶ germOf B} {j : germOf Y ⟶ germOf B}
    {s : germOf D ⟶ germOf X} {t : germOf D ⟶ germOf Y} {f g : germOf D ⟶ germOf B}
    (hc : IsCompact C.carrier) (hd : IsCompact D.carrier)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (h : GluedRegions a b i j) (hs : s ≫ i = f) (ht : t ≫ j = g)
    (ha : Function.Injective (point a)) (hb : Function.Injective (point b))
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g))
    (hl : Disjoint (Set.range (point a)) (Set.range (point s)))
    (hr : Disjoint (Set.range (point b)) (Set.range (point t)))
    (h1 : Meet a b) (h2 : Meet s t) : HasSelfGluingCoequalizer f g := by
  let u := germSumCone hc hd
  have il := sum_desc_injective hc hd a s ha (injective_factor hs hf) hl
  have ir := sum_desc_injective hc hd b t hb (injective_factor ht hg) hr
  obtain ⟨R,hR,l,r,k⟩ := (h1.sum_desc h2 hc hd).hasGluing (sum_compact hc hd) hx hy il ir
  obtain ⟨m,ml,mr,e,univ⟩ := Outward.loop_pushout u h.gluingSquare hs ht
    (u.desc_left a s) (u.desc_right a s) (u.desc_left b t) (u.desc_right b t) k.gluingSquare
  obtain ⟨onto,fibers⟩ := loop_points hc hd h hs ht k ml mr
  exact ⟨R,hR,m,e,univ,onto,fibers⟩

theorem selfGluingCoequalizer_split [LocallyCompactSpace ModelSpace] {M : sources.XManifold}
    {U V : Set M.base.space}
    {f g : germOf D ⟶ germOf (onSet M (U ∪ V))}
    (h : Meet f g) (hd : IsCompact D.carrier) (hu : IsCompact U) (hv : IsCompact V)
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g))
    (du : U ⊆ (spatialImage g)ᶜ) (dv : V ⊆ (spatialImage f)ᶜ) : HasSelfGluingCoequalizer f g := by
  have fu (z : D.carrier) : (point f z).val ∈ U :=
    (show (point f z).val ∈ U ∪ V from (point f z).property).resolve_right
      (fun h => dv h ⟨z,rfl⟩)
  have gv (z : D.carrier) : (point g z).val ∈ V :=
    (show (point g z).val ∈ U ∪ V from (point g z).property).resolve_left
      (fun h => du h ⟨z,rfl⟩)
  obtain ⟨s,t,hs,ht,hst⟩ := h.restrict_targets Set.subset_union_left Set.subset_union_right fu gv
  exact selfGluingCoequalizer_of_pieces (hu.inter hv) hd hu hv (gluedRegions_union M hu hv) hs ht
    (sub_injective _) (sub_injective _) hf hg
    (disjoint_sub_of_factor _ hs dv _ Set.inter_subset_right)
    (disjoint_sub_of_factor _ ht du _ Set.inter_subset_left) (meet_inter M U V) hst

theorem Meet.selfGluingCoequalizer [LocallyCompactSpace ModelSpace] {f g : germOf D ⟶ germOf B} (h : Meet f g)
    (hd : IsCompact D.carrier) (hb : IsCompact B.carrier)
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g))
    (dis : Disjoint (Set.range (point f)) (Set.range (point g))) : HasSelfGluingCoequalizer f g := by
  obtain ⟨M,K⟩ := B
  obtain ⟨U,V,hu,hv,rfl,du,dv⟩ := split_subset (M := M) (K := K) hd hb f g dis
  exact selfGluingCoequalizer_split h hd hu hv hf hg du dv

end Wormholes.Source.SmoothStack.GermRep
