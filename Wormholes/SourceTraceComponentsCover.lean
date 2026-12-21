module

public import Wormholes.SourceTraceComponentsDescent
public import Wormholes.SourceGermChart

/-!
# Gluing 𝓧-preserving local diffeomorphisms over a cover by embeddings

Agreement on test 𝓧-manifolds implies compatibility on points. This
allows descent without first constructing the base map.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ GermRep

universe u v h u' v' w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {X Y : sources.XManifold} {I : Type w} {U : I → sources.XManifold}

theorem glue_embeddings (p : ∀ i, U i ⟶ X) (hi : ∀ i, Function.Injective (p i).base.toFun)
    (hp : ∀ x, ∃ i, x ∈ Set.range (p i).base.toFun) (s : ∀ i, U i ⟶ Y)
    (hs : ∀ {T : sources.XManifold} (i j : I) (l : T ⟶ U i) (r : T ⟶ U j),
      l ≫ p i = r ≫ p j → l ≫ s i = r ≫ s j) :
    ∃! a : X ⟶ Y, ∀ i, p i ≫ a = s i := by
  have agree (i j : I) (x : (U i).base.space) (y : (U j).base.space)
      (e : (p i).base x = (p j).base y) : (s i).base x = (s j).base y := by
    obtain ⟨V,hy,f,hf⟩ := Spacetime.local_factor _ _ e
    let r := enter (U j) V
    obtain ⟨l,⟨_,hl⟩,_⟩ := factor_base (r ≫ p j) (p i) f hf
    let z : (part (U j) V).base.space := ⟨y,hy⟩
    have hz : l.base z = x :=
      hi i ((congrArg (fun a : part (U j) V ⟶ X => a.base z) hl).trans e.symm)
    rw [← hz]
    exact congrArg (fun a : part (U j) V ⟶ Y => a.base z) (hs i j l r hl)
  choose i x hx using (show ∀ z, ∃ i x, (p i).base x = z from hp)
  let k := fun z => (s (i z)).base (x z)
  have hk (j : I) (y : (U j).base.space) : k ((p j).base y) = (s j).base y :=
    agree _ j _ y (hx _)
  obtain ⟨a,⟨_,ha⟩,hu⟩ := glue_over_points p hp k s hk hs
  refine ⟨a,ha,fun b hb => hu b ⟨?_,hb⟩⟩
  funext z
  exact (congrArg b.base.toFun (hx z).symm).trans
    (congrArg (fun c : U (i z) ⟶ Y => c.base (x z)) (hb (i z)))

end Wormholes.Source.SmoothStack
