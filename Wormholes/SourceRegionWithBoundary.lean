module

public import Wormholes.SourceGermJoin
public import Wormholes.SourceJoinedComparison
public import Wormholes.SourceGermClopen
public import Wormholes.SourceGermFullSum
public import Wormholes.SourceGermSplit

/-!
# A compact region with its boundary identification

We represent the common boundary by S. An object of `RegionWithBoundaryMap S`
consists of a compact region X and a map of germs of spacetime S → X
identifying the points of S with the frontier of X. It keeps the full
germ of the identification. We impose no incoming or outgoing designation
here. The two pieces to be glued have the same S.

The quotient identifies regions by 𝓧-isomorphisms of their germs
intertwining the given boundary maps. For a compatible pair we prove
that the closed 𝓧-isomorphism class of the gluing is well defined.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

/-- The germ obtained by gluing represents the closed 𝓧-manifold of class c. -/
def GluedClass {X Y : sources.GermRep} (p : germOf S ⟶ germOf X) (q : germOf S ⟶ germOf Y) (closedClass₁ :
    sources.ClosedIsoClass) : Prop :=
  ∃ (T : sources.GermRep) (i : germOf X ⟶ germOf T) (j : germOf Y ⟶ germOf T),
    GluedRegions p q i j ∧ ∃ n : sources.ClosedXManifold,
      Nonempty (germOf T ≅ (fullGerm sources).obj (sources.underlying n)) ∧ sources.classOf n.1 n.2 =
        closedClass₁

theorem GluedClass.unique {X Y : sources.GermRep} {p : germOf S ⟶ germOf X} {q : germOf S ⟶ germOf Y}
    {closedClass₁ closedClass₂ : sources.ClosedIsoClass} (h : GluedClass p q closedClass₁)
      (k : GluedClass p q closedClass₂) : closedClass₁ = closedClass₂ := by
  obtain ⟨T,i,j,a,m,⟨e⟩,rfl⟩ := h
  obtain ⟨U,l,r,b,n,⟨f⟩,rfl⟩ := k
  let _ := isCompact_iff_compactSpace.mp (fullGerm_compact m)
  have ht : IsCompact T.carrier := isCompact_iff_compactSpace.mpr
    (homeomorph (X := (wholeManifold sources).obj (sources.underlying m)) e.symm).compactSpace
  obtain ⟨g,_,_⟩ := a.comparison b ht
  exact closed_class_unique (m := m) (n := n) e (g ≪≫ f)

/-- A compact region together with a parametrization of its whole boundary.
The map on germs records how the ambient 𝓧-structures are identified. -/
structure RegionWithBoundaryMap (S : sources.GermRep) where
  region : sources.GermRep
  compact : IsCompact region.carrier
  boundaryMap : germOf S ⟶ germOf region
  injective : Function.Injective (point boundaryMap)
  boundary : spatialImage boundaryMap = frontier region.carrier

namespace RegionWithBoundaryMap

def same (S : sources.GermRep) : Setoid (RegionWithBoundaryMap S) where
  r x y := ∃ e : germOf x.region ≅ germOf y.region, x.boundaryMap ≫ e.hom = y.boundaryMap
  iseqv := {
    refl := fun x => ⟨Iso.refl _,Category.comp_id _⟩
    symm := by
      rintro x y ⟨e,h⟩
      exact ⟨e.symm,by rw [← h]; simp⟩
    trans := by
      rintro x y z ⟨e,h⟩ ⟨d,k⟩
      exact ⟨e ≪≫ d,by rw [Iso.trans_hom,← Category.assoc,h,k]⟩ }

def Class (S : sources.GermRep) := Quotient (same S)

def ofRegion (x : RegionWithBoundaryMap S) : Class S := Quotient.mk _ x

theorem ofRegion_eq {x y : RegionWithBoundaryMap S} :
    x.ofRegion = y.ofRegion ↔ ∃ e : germOf x.region ≅ germOf y.region, x.boundaryMap ≫ e.hom = y.boundaryMap :=
  Quotient.eq

def Glues (x y : RegionWithBoundaryMap S) (closedClass₁ : sources.ClosedIsoClass) : Prop :=
  GluedClass x.boundaryMap y.boundaryMap closedClass₁

variable {x y x' y' : RegionWithBoundaryMap S} {closedClass₁ closedClass₂ : sources.ClosedIsoClass}

theorem Glues.congr (h : x.Glues y closedClass₁) (ex : x.ofRegion = x'.ofRegion)
    (ey : y.ofRegion = y'.ofRegion) : x'.Glues y' closedClass₁ := by
  obtain ⟨u,hu⟩ := ofRegion_eq.mp ex
  obtain ⟨v,hv⟩ := ofRegion_eq.mp ey
  obtain ⟨T,i,j,k,n⟩ := h
  exact ⟨T,_,_,k.of_iso (Iso.refl _) u v (by simpa using hu) (by simpa using hv),n⟩

theorem Glues.unique (h : x.Glues y closedClass₁) (k : x.Glues y closedClass₂) : closedClass₁ = closedClass₂ :=
  GluedClass.unique h k

namespace Class

def Glues (p q : Class S) (closedClass₁ : sources.ClosedIsoClass) : Prop :=
  Quotient.liftOn₂ p q (fun x y => x.Glues y closedClass₁) (by
    intro x y x' y' hx hy
    have ex := ofRegion_eq.mpr hx
    have ey := ofRegion_eq.mpr hy
    exact propext ⟨fun h => h.congr ex ey,fun h => h.congr ex.symm ey.symm⟩)

theorem Glues.unique {p q : Class S} (h : p.Glues q closedClass₁) (k : p.Glues q closedClass₂) : closedClass₁ =
    closedClass₂ := by
  induction p, q using Quotient.inductionOn₂ with
  | _ x y => exact RegionWithBoundaryMap.Glues.unique (x := x) (y := y) h k

end Class

abbrev Compatible (S : sources.GermRep) := {p : Class S × Class S // ∃ closedClass₁, p.1.Glues p.2 closedClass₁}

def glue (p : Compatible S) : sources.ClosedIsoClass := p.property.choose

theorem glue_eq (p : Compatible S) (h : p.val.1.Glues p.val.2 closedClass₁) : glue p = closedClass₁ :=
  (Class.Glues.unique p.property.choose_spec h)

end RegionWithBoundaryMap

end Wormholes.Source.SmoothStack.GermRep
