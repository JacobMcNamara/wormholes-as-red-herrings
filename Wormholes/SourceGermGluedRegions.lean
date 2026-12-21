module

public import Wormholes.SourceDescentSquare
public import Wormholes.SourceGermRestrictBoundary

/-!
# Gluing two regions along a common boundary (§3.1)

The maps of germs agree on the common boundary. Compatible maps
from the two pieces extend to their union. This is `gluingSquare`,
a weak pushout for a higher sheaf and a pushout for an ordinary
stack. On points the maps from the pieces are injective, their
images cover the union and they intersect precisely along the
specified boundary. `GluedRegions.comparison` uses these properties
to compare two gluings without requiring uniqueness of extensions.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

structure GluedRegions (p : germOf S ⟶ germOf X) (q : germOf S ⟶ germOf Y) (i : germOf X ⟶ germOf T)
    (j : germOf Y ⟶ germOf T) : Prop where
  gluingSquare : descentLevel.Square p q i j
  left : Function.Injective (point i)
  right : Function.Injective (point j)
  cover : ∀ t : T.carrier, (∃ x, point i x = t) ∨ (∃ y, point j y = t)
  meet : ∀ (x : X.carrier) (y : Y.carrier), point i x = point j y →
    ∃ s : S.carrier, point p s = x ∧ point q s = y

def HasGluing (p : germOf S ⟶ germOf X) (q : germOf S ⟶ germOf Y) : Prop :=
  ∃ (T : sources.GermRep) (_ : IsCompact T.carrier) (i : germOf X ⟶ germOf T) (j : germOf Y ⟶ germOf T),
    GluedRegions p q i j

theorem GluedRegions.of_iso {S' X' Y' : sources.GermRep}
    {p : germOf S ⟶ germOf X} {q : germOf S ⟶ germOf Y} {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    (h : GluedRegions p q i j) (a : germOf S ≅ germOf S') (b : germOf X ≅ germOf X') (c : germOf Y ≅ germOf Y')
    {p' : germOf S' ⟶ germOf X'} {q' : germOf S' ⟶ germOf Y'}
    (e : p ≫ b.hom = a.hom ≫ p') (d : q ≫ c.hom = a.hom ≫ q') :
    GluedRegions p' q' (b.inv ≫ i) (c.inv ≫ j) := by
  refine ⟨h.gluingSquare.of_iso a b c (Iso.refl _) e d (by simp) (by simp),?_,?_,?_,?_⟩
  · intro x y eq
    rw [point_comp,point_comp] at eq
    exact (homeomorph b).symm.injective (h.left eq)
  · intro x y eq
    rw [point_comp,point_comp] at eq
    exact (homeomorph c).symm.injective (h.right eq)
  · intro t
    rcases h.cover t with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact Or.inl ⟨point b.hom x, by rw [point_comp, ← point_comp b.hom b.inv, b.hom_inv_id, point_id]⟩
    · exact Or.inr ⟨point c.hom y, by rw [point_comp, ← point_comp c.hom c.inv, c.hom_inv_id, point_id]⟩
  · intro x y he
    rw [point_comp,point_comp] at he
    obtain ⟨s,hx,hy⟩ := h.meet _ _ he
    refine ⟨point a.hom s,?_,?_⟩
    · rw [← point_comp, ← e, point_comp, hx, ← point_comp, b.inv_hom_id, point_id]
    · rw [← point_comp, ← d, point_comp, hy, ← point_comp, c.inv_hom_id, point_id]

theorem HasGluing.of_iso {S' X' Y' : sources.GermRep}
    {p : germOf S ⟶ germOf X} {q : germOf S ⟶ germOf Y}
    (h : HasGluing p q) (a : germOf S ≅ germOf S') (b : germOf X ≅ germOf X') (c : germOf Y ≅ germOf Y')
    {p' : germOf S' ⟶ germOf X'} {q' : germOf S' ⟶ germOf Y'}
    (e : p ≫ b.hom = a.hom ≫ p') (d : q ≫ c.hom = a.hom ≫ q') :
    HasGluing p' q' := by
  obtain ⟨T,hT,_,_,gluing⟩ := h
  exact ⟨T,hT,_,_,gluing.of_iso a b c e d⟩

end Wormholes.Source.SmoothStack.GermRep
