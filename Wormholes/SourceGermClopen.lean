module

public import Wormholes.SourceGermClosed
public import Wormholes.SourceGermInjective

/-!
# A compact open subset of an 𝓧-manifold as a closed 𝓧-manifold

Restricting the ambient 𝓧-manifold to its open subset gives a compact
manifold with a global 𝓧-structure. The germ determines the isomorphism
class of this presentation.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory TopologicalSpace

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

theorem closed_presentation {T : sources.GermRep} (ht : IsCompact T.carrier) (ho : IsOpen T.carrier) :
    ∃ m : sources.ClosedXManifold, Nonempty ((germs sources).obj T ≅ (fullGerm sources).obj
      (sources.underlying m)) := by
  let U : Opens T.ambient.base.space := ⟨T.carrier,ho⟩
  let m : sources.ClosedXManifold :=
    ⟨⟨(T.patch U).ambient.base,isCompact_iff_compactSpace.mp ht⟩,(T.patch U).ambient.fiber⟩
  let i : (wholeManifold sources).obj (sources.underlying m) ⟶ T :=
    ⟨(T.incl U).arrow,fun x _ => x.property⟩
  have hi : shrink sources i :=
    ⟨Subtype.val_injective, fun y hy => ⟨⟨y,hy⟩,Set.mem_univ _,rfl⟩⟩
  let _ := shrink_iso i hi
  exact ⟨m,⟨(asIso ((germs sources).map i)).symm⟩⟩

theorem closed_class_unique {T : sources.GermRep} {m n : sources.ClosedXManifold}
    (e : (germs sources).obj T ≅ (fullGerm sources).obj (sources.underlying m))
    (d : (germs sources).obj T ≅ (fullGerm sources).obj (sources.underlying n)) :
    sources.classOf m.1 m.2 = sources.classOf n.1 n.2 :=
  (classOf_eq_iff_germ sources m.1 n.1 m.2 n.2).mpr ⟨e.symm ≪≫ d⟩

end Wormholes.Source.SmoothStack.GermRep
