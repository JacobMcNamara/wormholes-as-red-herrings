module

public import Wormholes.SourceGermPoints
public import Wormholes.SourceGermCommonNeighborhood

/-!
# Complementary sides fill an open neighborhood

Near a common boundary  the preimages of the two subsets cover a neighborhood.
When the two boundary maps become equal, the common image is therefore
interior to the target. The proof refines representatives until they
agree as 𝓧-preserving local diffeomorphisms on the whole domain being used.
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
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)
variable {D : sources.GermRep}

/-- The two sides together cover a neighborhood of the common boundary. -/
def Fills (f : germOf S ⟶ germOf X) (g : germOf S ⟶ germOf Y) : Prop :=
  ∃ (D : sources.GermRep) (s : D ⟶ S) (_ : shrink sources s) (p : D ⟶ X) (q : D ⟶ Y),
    (germFunctor).map s ≫ f = (germFunctor).map p ∧ (germFunctor).map s ≫ g = (germFunctor).map q ∧
      ∀ z, p.arrow.base z ∈ X.carrier ∨ q.arrow.base z ∈ Y.carrier

private theorem pull_rep (p : D ⟶ X) (i : germOf X ⟶ germOf T) :
    ∃ (R : sources.GermRep) (r : R ⟶ D) (_ : shrink sources r) (a : R ⟶ T),
      (germFunctor).map r ≫ (germFunctor).map p ≫ i = (germFunctor).map a ∧
      ∀ z, p.arrow.base (r.arrow.base z) ∈ X.carrier → a.arrow.base z ∈ T.carrier := by
  obtain ⟨U,u,hu,v,hv⟩ := representative i
  obtain ⟨R,r,hr,w,e⟩ := pull_shrink p u hu
  refine ⟨R,r,hr,w ≫ v,?_,?_⟩
  · rw [← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc, hv,
      Functor.map_comp]
  · intro z hz
    apply v.valid
    apply mem_of_shrink u hu
    change (w ≫ u).arrow.base z ∈ X.carrier
    rw [← e]
    exact hz

private theorem fill_rep (p : D ⟶ X) (q : D ⟶ Y) (i : germOf X ⟶ germOf T) (j : germOf Y ⟶ germOf T)
    (hf : ∀ z, p.arrow.base z ∈ X.carrier ∨ q.arrow.base z ∈ Y.carrier)
    (he : (germFunctor).map p ≫ i = (germFunctor).map q ≫ j) :
    ∃ (R : sources.GermRep) (r : R ⟶ D) (_ : shrink sources r) (a : R ⟶ T),
      (germFunctor).map r ≫ (germFunctor).map p ≫ i = (germFunctor).map a ∧ ∀ z, a.arrow.base z ∈ T.carrier := by
  obtain ⟨U,u,hu,a,ha,hpa⟩ := pull_rep p i
  obtain ⟨V,v,hv,b,hb,hqb⟩ := pull_rep q j
  obtain ⟨W,l,hl,r,e⟩ := pull_shrink u v hv
  have h1 : (germFunctor).map (l ≫ u) ≫ (germFunctor).map p ≫ i = (germFunctor).map (l ≫ a) := by
    rw [Functor.map_comp,Category.assoc,ha,Functor.map_comp]
  have h2 : (germFunctor).map (l ≫ a) = (germFunctor).map (r ≫ b) := by
    rw [← h1,e,he,Functor.map_comp,Category.assoc,hb,Functor.map_comp]
  obtain ⟨R,t,ht,et⟩ := (map_eq_iff _ _).mp h2
  refine ⟨R,t ≫ l ≫ u,(shrink sources).comp_mem _ _ ht ((shrink sources).comp_mem _ _ hl hu),
    t ≫ l ≫ a,?_,?_⟩
  · rw [Functor.map_comp,Category.assoc,h1,Functor.map_comp _ t (l ≫ a)]
  · intro z
    rcases hf ((l ≫ u).arrow.base (t.arrow.base z)) with hx|hy
    · exact hpa _ hx
    · rw [e] at hy
      rw [et]
      exact hqb _ hy

theorem Fills.interior {f : germOf S ⟶ germOf X} {g : germOf S ⟶ germOf Y}
    (h : Fills f g) {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    (e : f ≫ i = g ≫ j) (x : S.carrier) :
    (point (f ≫ i) x).val ∈ interior T.carrier := by
  obtain ⟨D,s,hs,p,q,hp,hq,hf⟩ := h
  have he : (germFunctor).map p ≫ i = (germFunctor).map q ≫ j := by
    rw [← hp,← hq,Category.assoc,Category.assoc,e]
  obtain ⟨R,r,hr,a,ha,hall⟩ := fill_rep p q i j hf he
  have ht := (shrink sources).comp_mem _ _ hr hs
  have eq : (germFunctor).map (r ≫ s) ≫ (f ≫ i) = (germFunctor).map a := by
    rw [Functor.map_comp,Category.assoc,← Category.assoc ((germFunctor).map s),hp,ha]
  obtain ⟨z,hz,ez⟩ := ht.2 x.property
  have hx : ⟨(r ≫ s).arrow.base z,(r ≫ s).valid hz⟩ = x := Subtype.ext ez
  have hy := point_of_rep (f ≫ i) (r ≫ s) a eq ⟨z,hz⟩
  rw [hx] at hy
  rw [hy]
  apply interior_maximal _ (Spacetime.open_range a.arrow.base) (Set.mem_range_self z)
  rintro _ ⟨w,rfl⟩
  exact hall w

end Wormholes.Source.SmoothStack.GermRep
