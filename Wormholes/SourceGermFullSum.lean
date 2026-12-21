module

public import Wormholes.SourceClosedUnion
public import Wormholes.SourceGermSum
public import Wormholes.SourceGermClosed

/-!
# Empty and disjoint closed presentations in the germ category

The compact subset of a full presentation is the whole manifold.
For a disjoint union of two entire manifolds its two images cover the
ambient disjoint union, giving the full presentation of the sum.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

def fullGerm_initial (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) :
    Limits.IsInitial ((fullGerm sources).obj (sources.underlying sources.emptyPresentation)) :=
  empty_initial ((wholeManifold sources).obj (sources.underlying sources.emptyPresentation))
    (Set.eq_empty_iff_forall_notMem.mpr fun x _ => (show ULift.{u} Empty from x).down.elim)

theorem fullGerm_compact (m : sources.ClosedXManifold) :
    IsCompact ((wholeManifold sources).obj (sources.underlying m)).carrier := by
  let _ := m.1.property
  exact isCompact_univ (X := m.1.val.space)

theorem sum_wholeManifold (M N : sources.XManifold) :
    sum ((wholeManifold sources).obj M) ((wholeManifold sources).obj N) =
      (wholeManifold sources).obj (sumCone M N).apex := by
  apply congrArg (onSet (sources := sources) (sumCone M N).apex)
  apply Set.eq_univ_of_forall
  intro z
  rcases sumCone_cover M N z with ⟨x,hx⟩ | ⟨y,hy⟩
  · exact Or.inl ⟨x,Set.mem_univ _,hx⟩
  · exact Or.inr ⟨y,Set.mem_univ _,hy⟩

def fullGerm_union.withApex {C : Type*} [Category C] {X Y Z : C}
    (p : Outward.UnionCone X Y) (e : p.apex = Z) : Outward.UnionCone X Y where
  apex := Z
  leftMap := p.leftMap ≫ eqToHom e
  rightMap := p.rightMap ≫ eqToHom e
  universal := by
    subst Z
    simpa only [eqToHom_refl, Category.comp_id] using @p.universal

def fullGerm_union (m n : sources.ClosedXManifold) :
    Outward.UnionCone ((fullGerm sources).obj (sources.underlying m)) ((fullGerm sources).obj
      (sources.underlying n)) :=
  fullGerm_union.withApex (Z := (fullGerm sources).obj (sources.underlying (sources.sumPresentation m n)))
    (germSumCone (fullGerm_compact m) (fullGerm_compact n))
    (congrArg (germs sources).obj (sum_wholeManifold (sources.underlying m) (sources.underlying n)))

theorem fullGerm_union_apex (m n : sources.ClosedXManifold) :
    (fullGerm_union m n).apex = (fullGerm sources).obj (sources.underlying (sources.sumPresentation m n)) := rfl

end Wormholes.Source.SmoothStack.GermRep
