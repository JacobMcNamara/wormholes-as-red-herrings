module

public import Wormholes.SourceGerm
public import Wormholes.SourceModuli

/-!
# The germ along the entire 𝓧-manifold

An open embedding that identifies a subset with an entire 𝓧-manifold
is an 𝓧-isomorphism. Hence a map of germs with domain the germ along
an entire manifold is given by a unique global 𝓧-preserving local
diffeomorphism. In particular, for closed 𝓧-manifolds we recover the
original 𝓧-isomorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X Y : sources.GermRep}

theorem isIso_of_shrink_full (s : Y ⟶ X) (hs : shrink sources s) (hx : X.carrier = Set.univ) :
    IsIso s := by
  have him (x : X.ambient.base.space) : (𝟙 X : X ⟶ X).arrow.base x ∈ Set.range s.arrow.base.toFun := by
    obtain ⟨y,_,hy⟩ := hs.2 (show x ∈ X.carrier from hx.symm ▸ Set.mem_univ x)
    exact ⟨y,hy⟩
  obtain ⟨g,hg,_⟩ := factor (𝟙 X) s hs him
  let := mono_of_injective s hs.1
  refine ⟨⟨g,(cancel_mono s).mp ?_,hg⟩⟩
  rw [Category.assoc,hg,Category.comp_id,Category.id_comp]

theorem map_bijective_of_full (X Y : sources.GermRep) (hx : X.carrier = Set.univ) :
    Function.Bijective ((germs sources).map : (X ⟶ Y) → ((germs sources).obj X ⟶ (germs sources).obj Y)) := by
  constructor
  · intro f g he
    obtain ⟨T,s,hs,e⟩ := (map_eq_iff f g).mp he
    let := isIso_of_shrink_full s hs hx
    exact (cancel_epi s).mp e
  · intro f
    obtain ⟨T,s,hs,g,e⟩ := representative f
    let := isIso_of_shrink_full s hs hx
    refine ⟨inv s ≫ g,?_⟩
    rw [Functor.map_comp, ← e, ← Category.assoc, ← Functor.map_comp,
      IsIso.inv_hom_id, (germs sources).map_id, Category.id_comp]

variable (sources)

/-- Regard the entire ambient 𝓧-manifold as its distinguished subset. -/
def wholeManifold : sources.XManifold ⥤ sources.GermRep where
  obj M := ⟨M,Set.univ⟩
  map f := ⟨f,fun _ _ => Set.mem_univ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def fullGerm : sources.XManifold ⥤ (shrink sources).Localization := wholeManifold sources ⋙ germs sources

instance fullGerm_faithful : (fullGerm sources).Faithful where
  map_injective {M N} _ _ h := congrArg Hom.arrow
    ((map_bijective_of_full ((wholeManifold sources).obj M) ((wholeManifold sources).obj N) rfl).1 h)

instance fullGerm_full : (fullGerm sources).Full where
  map_surjective {M N} f := by
    obtain ⟨g,hg⟩ :=
      (map_bijective_of_full ((wholeManifold sources).obj M) ((wholeManifold sources).obj N) rfl).2 f
    exact ⟨g.arrow,hg⟩

def fullGerm_fullyFaithful : (fullGerm sources).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (fullGerm sources)

theorem classOf_eq_iff_germ (M N : CompactBase.{u} smoothModel) (x : sources.XStructureOnClosed M)
    (y : sources.XStructureOnClosed N) :
    sources.classOf M x = sources.classOf N y ↔
      Nonempty ((fullGerm sources).obj (sources.withStructure M.val x) ≅ (fullGerm sources).obj
        (sources.withStructure N.val y)) := by
  change (Quotient.mk sources.related ⟨M,x⟩ = Quotient.mk sources.related ⟨N,y⟩) ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨e⟩
    exact ⟨(fullGerm sources).mapIso e⟩
  · rintro ⟨e⟩
    exact ⟨(fullGerm sources).preimageIso e⟩

end Wormholes.Source.SmoothStack.GermRep
