module

public import Wormholes.SourceRegionWithBoundary
public import Wormholes.SourceGermClosure

/-!
# Recovering a closed 𝓧-manifold by gluing two regions with specified boundary maps

Cutting a loop at a second common boundary expresses the original closed 𝓧-manifold
as a binary gluing. The maps out of the pieces are compared by their
universal properties in the category of germs of spacetime.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {S : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

open Wormholes.Spatial.Germ

variable {C D X Y B T : sources.GermRep}

/-- Once a geometric gluing exists, every pushout of the same
identifications also has the required description on points. -/
theorem HasGluing.gluedRegions {a : germOf S ⟶ germOf X} {b : germOf S ⟶ germOf Y}
    {i : germOf X ⟶ germOf B} {j : germOf Y ⟶ germOf B}
    (h : HasGluing a b) (p : IsPushout a b i j) : GluedRegions a b i j := by
  obtain ⟨U,_,l,r,k⟩ := h
  let e : germOf U ≅ germOf B := k.gluingSquare.isoIsPushout _ _ p
  have el (x : X.carrier) : homeomorph e (point l x) = point i x := by
    rw [homeomorph_apply, ← point_comp]
    simp only [e, IsPushout.inl_isoIsPushout_hom]
  have er (y : Y.carrier) : homeomorph e (point r y) = point j y := by
    rw [homeomorph_apply, ← point_comp]
    simp only [e, IsPushout.inr_isoIsPushout_hom]
  refine ⟨p,fun x y he => k.left ((homeomorph e).injective (by rw [el,el,he])),
    fun x y he => k.right ((homeomorph e).injective (by rw [er,er,he])),?_,?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := (homeomorph e).surjective z
    rcases k.cover w with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact Or.inl ⟨x,(el x).symm⟩
    · exact Or.inr ⟨y,(er y).symm⟩
  · exact fun x y he => k.meet x y ((homeomorph e).injective (by rw [el,er,he]))

theorem SelfGluingCoequalizer.symm {f g : germOf D ⟶ germOf B} {m : germOf B ⟶ germOf T}
    (h : SelfGluingCoequalizer f g m) :
    SelfGluingCoequalizer g f m where
  agree := h.agree.symm
  universal _ e := h.universal _ e.symm
  onto := h.onto
  fibers x y e := by
    rcases h.fibers x y e with hx | ⟨z,hx,hy⟩ | ⟨z,hy,hx⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inr ⟨z,hy,hx⟩)
    · exact Or.inr (Or.inl ⟨z,hx,hy⟩)

theorem ClosureClass.symm {f g : germOf D ⟶ germOf B} {closedClass : sources.ClosedIsoClass}
    (h : ClosureClass f g closedClass) :
    ClosureClass g f closedClass := by
  obtain ⟨T,m,k,n,p,hc⟩ := h
  exact ⟨T,m,k.symm,n,p,hc⟩

/-- The two components of the boundary identification are respectively the cut
and the two ends already used to close up the region. -/
theorem RegionWithBoundaryMap.glues_of_loop {x y : RegionWithBoundaryMap (sum C D)} {closedClass :
    sources.ClosedIsoClass}
    (hc : IsCompact C.carrier) (hd : IsCompact D.carrier)
    {a : germOf C ⟶ germOf x.region} {b : germOf C ⟶ germOf y.region}
    {s : germOf D ⟶ germOf x.region} {t : germOf D ⟶ germOf y.region}
    {i : germOf x.region ⟶ germOf B} {j : germOf y.region ⟶ germOf B}
    {f g : germOf D ⟶ germOf B}
    (px : (germSumCone hc hd).desc a s = x.boundaryMap)
    (py : (germSumCone hc hd).desc b t = y.boundaryMap)
    (h : GluedRegions a b i j) (hs : s ≫ i = f) (ht : t ≫ j = g)
    (hj : HasGluing x.boundaryMap y.boundaryMap) (d : ClosureClass f g closedClass) : x.Glues y closedClass := by
  obtain ⟨T,_,l,r,k⟩ := hj
  refine ⟨T,l,r,k,?_⟩
  rw [← px,← py] at k
  let u := germSumCone hc hd
  obtain ⟨m,ml,mr,e,univ⟩ := Outward.loop_pushout u h.gluingSquare hs ht
    (u.desc_left a s) (u.desc_right a s) (u.desc_left b t) (u.desc_right b t) k.gluingSquare
  obtain ⟨onto,fibers⟩ := loop_points hc hd h hs ht k ml mr
  have hm : SelfGluingCoequalizer f g m := ⟨e,univ,onto,fibers⟩
  obtain ⟨U,n,hn,q,⟨v⟩,eq⟩ := d
  obtain ⟨w,_,_⟩ := hm.compare hn
  exact ⟨q,⟨w ≪≫ v⟩,eq⟩

end Wormholes.Source.SmoothStack.GermRep
