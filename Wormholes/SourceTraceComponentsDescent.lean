module

public import Wormholes.SourceDescentMaps

/-!
# Gluing 𝓧-preserving local diffeomorphisms on a covering family

A matching condition formulated on test 𝓧-manifolds suffices for
descent. One can prescribe the map of points on a smooth base. Smooth
étaleness of the resulting map follows locally from the given arrows.
-/

@[expose] public section

namespace Wormholes.Source

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe u v u' v' w

namespace Indexed

variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  [hG : ∀ S : C, IsGroupoid (F.obj (.mk (op S)))]
  {J : GrothendieckTopology C} [F.IsStack J]
  {X Y : F.CoGrothendieck} {I : Type w} {U : I → F.CoGrothendieck}

theorem descend_of_cover (p : ∀ i, U i ⟶ X)
    (hp : Sieve.ofArrows (fun i => (U i).base) (fun i => (p i).base) ∈ J X.base)
    (f : X.base ⟶ Y.base) (s : ∀ i, U i ⟶ Y) (bs : ∀ i, (s i).base = (p i).base ≫ f)
    (hs : ∀ {T : F.CoGrothendieck} (i j : I) (l : T ⟶ U i) (r : T ⟶ U j),
      l ≫ p i = r ≫ p j → l ≫ s i = r ≫ s j) :
    ∃! a : X ⟶ Y, a.base = f ∧ ∀ i, p i ≫ a = s i := by
  let q := fun i => (p i).base
  let D := (F.toDescentData q).obj X.fiber
  let t (i : I) : patch D i ⟶ X := Binary.leg (F := F) (q i) (𝟙 (D.obj i))
  have ht : Matches D t := (matches_iff D X.fiber (fun i => 𝟙 (D.obj i))).mpr
    ⟨𝟙 D,fun _ => rfl⟩
  have leg (i : I) := factor_base (t i) (p i) (𝟙 _) (Category.id_comp _)
  let b (i : I) := (leg i).choose
  have bb (i : I) : (b i).base = 𝟙 (U i).base := (leg i).choose_spec.1.1
  have eb (i : I) : b i ≫ p i = t i := (leg i).choose_spec.1.2
  have iso (i : I) : IsIso (b i) := by
    have : IsIso (b i).base := by rw [bb]; infer_instance
    have : IsIso (b i).fiber := (hG _).all_isIso _
    exact homOver_isIso (X := patch D i) (Y := U i) (b i).base (b i).fiber
  have bs' (i : I) : (b i ≫ s i).base = q i ≫ f := by
    change (b i).base ≫ (s i).base = _
    rw [bb,Category.id_comp,bs]
  have hs' : Matches D (fun i => b i ≫ s i) := by
    intro O i j l r e
    rw [← Category.assoc,← Category.assoc]
    apply hs
    rw [Category.assoc, Category.assoc, eb, eb]
    exact ht i j l r e
  obtain ⟨a,⟨ba,ha⟩,hu⟩ := descend D hp t (fun _ => rfl) ht Y f _ bs' hs'
  refine ⟨a,⟨ba,?_⟩,?_⟩
  · intro i
    apply (cancel_epi (b i)).mp
    rw [← Category.assoc,eb,ha]
  · rintro c ⟨bc,hc⟩
    exact hu c ⟨bc,fun i => by rw [← eb,Category.assoc,hc]⟩

end Indexed

namespace SmoothStack

open Wormholes.Spatial.Germ Filter
open scoped Manifold ContDiff Topology

universe h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {X Y : sources.XManifold} {I : Type w} {U : I → sources.XManifold}

/-- If a point map is given by compatible 𝓧-preserving local diffeomorphisms on a cover,
it lifts uniquely to an 𝓧-preserving local diffeomorphism with the prescribed restrictions. -/
theorem glue_over_points (p : ∀ i, U i ⟶ X)
    (hp : ∀ x, ∃ i, x ∈ Set.range (p i).base.toFun)
    (k : X.base.space → Y.base.space) (s : ∀ i, U i ⟶ Y)
    (hk : ∀ i x, k ((p i).base x) = (s i).base x)
    (hs : ∀ {T : sources.XManifold} (i j : I) (l : T ⟶ U i) (r : T ⟶ U j),
      l ≫ p i = r ≫ p j → l ≫ s i = r ≫ s j) :
    ∃! a : X ⟶ Y, a.base.toFun = k ∧ ∀ i, p i ≫ a = s i := by
  have he : IsLocalDiffeomorph smoothModel smoothModel ∞ k := by
    intro x
    obtain ⟨i,y,rfl⟩ := hp x
    let d := (p i).base.etale y
    apply Rule.etale_congr (d.localInverse_isLocalDiffeomorphAt.comp smoothModel _ ((s i).base.etale _))
    filter_upwards [d.localInverse_eventuallyEq_right] with z hz
    exact (hk i (d.localInverse z)).symm.trans (congrArg k hz)
  let f : X.base ⟶ Y.base := ⟨k,he⟩
  have cov : Sieve.ofArrows (fun i => (U i).base) (fun i => (p i).base) ∈
      Spacetime.site smoothModel X.base := by
    apply (Spacetime.mem_site_iff _).mpr
    intro x
    obtain ⟨i,hi⟩ := hp x
    exact ⟨_,_,Sieve.ofArrows_mk _ _ i,hi⟩
  obtain ⟨a,⟨ha,ea⟩,ua⟩ := Indexed.descend_of_cover p cov f s
    (fun i => Spacetime.hom_ext fun y => (hk i y).symm) hs
  refine ⟨a,⟨congrArg Spacetime.Hom.toFun ha,ea⟩,?_⟩
  rintro b ⟨hb,eb⟩
  exact ua b ⟨Spacetime.hom_ext (congrFun hb),eb⟩

end SmoothStack
end Wormholes.Source
