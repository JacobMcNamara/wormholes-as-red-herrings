module

public import Wormholes.SourceChartedStructures
public import Wormholes.SourcePiecesSum
public import Wormholes.SourceJoinedComparison

/-!
# The fixed compact cover used for continuity of descent

Cover K by disjoint compact pieces indexed by i and one further
compact piece. Their intersections are described by disjoint
overlaps indexed by j. Each overlap maps into a specified piece
and into the further piece. In the application the first pieces
are short cylinders and the further piece is fixed.

`CompactDiagram` specifies these domains and incidence maps. A
`Cover` realizes the diagram on K. For a finite family and Hausdorff
K the cover is a quotient of the disjoint union. Two realizations
therefore have a canonical homeomorphism. This topological cover
serves a different purpose from an open cover in the sheaf condition.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ
open GermRep Set TopologicalSpace GeometricAmplitude
open scoped Topology

universe u v h v' u' w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}


variable {ι κ : Type w}

structure CompactDiagram (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) (ι κ : Type w) where
  patch : ι → CompHaus.{u}
  base : CompHaus.{u}
  overlap : κ → sources.GermRep
  compact : ∀ j, IsCompact (overlap j).carrier
  patchOf : κ → ι
  intoPatch : ∀ j, C((overlap j).carrier,patch (patchOf j))
  intoBase : ∀ j, C((overlap j).carrier,base)
  inj : ∀ j, Function.Injective (intoBase j)
  disjoint : ∀ {j k} x y, intoBase j x = intoBase k y → j = k

namespace CompactDiagram

variable (D : CompactDiagram sources ι κ)

structure Cover (K : Type u) [TopologicalSpace K] where
  left : ∀ i, C(D.patch i,K)
  right : C(D.base,K)
  left_inj : ∀ i, Function.Injective (left i)
  right_inj : Function.Injective right
  index : ∀ {i k} x y, left i x = left k y → i = k
  agrees : ∀ j x, left (D.patchOf j) (D.intoPatch j x) = right (D.intoBase j x)
  covers : ∀ k, (∃ i x, left i x = k) ∨ ∃ y, right y = k
  exact_on_overlap : ∀ i x y, left i x = right y → ∃ j z, D.intoBase j z = y

abbrev Domain := (Σ i, D.patch i) ⊕ D.base

namespace Cover

variable {D} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
  (c : D.Cover K) (d : D.Cover L)

def eval : C(D.Domain,K) where
  toFun := Sum.elim (fun x => c.left x.1 x.2) c.right
  continuous_toFun := continuous_sum_dom.mpr
    ⟨continuous_sigma_iff.mpr fun i => (c.left i).continuous,c.right.continuous⟩

theorem onto : Function.Surjective c.eval := by
  intro k
  rcases c.covers k with ⟨i,x,rfl⟩|⟨y,rfl⟩
  · exact ⟨.inl ⟨i,x⟩,rfl⟩
  · exact ⟨.inr y,rfl⟩

theorem quotient [Finite ι] [T2Space K] : Topology.IsQuotientMap c.eval :=
  c.eval.continuous.isClosedMap.isQuotientMap c.eval.continuous c.onto

theorem sameLeft {i j : ι} {x : D.patch i} {y : D.patch j} (e : c.left i x = c.left j y) :
    d.left i x = d.left j y := by
  obtain rfl := c.index x y e
  exact congrArg (d.left i) (c.left_inj i e)

theorem sameCross {i : ι} {x : D.patch i} {y : D.base} (e : c.left i x = c.right y) :
    d.left i x = d.right y := by
  obtain ⟨j,z,rfl⟩ := c.exact_on_overlap _ _ _ e
  exact (c.sameLeft d (e.trans (c.agrees j z).symm)).trans (d.agrees _ _)

theorem factors : Function.FactorsThrough d.eval c.eval := by
  rintro (⟨i,x⟩|x) (⟨j,y⟩|y) e
  · exact c.sameLeft d (i := i) (j := j) (x := x) (y := y) e
  · exact c.sameCross d (i := i) (x := x) (y := y) e
  · exact (c.sameCross d (i := j) (x := y) (y := x) e.symm).symm
  · exact congrArg d.right (c.right_inj (a₁ := x) (a₂ := y) e)

variable [Finite ι] [T2Space K] [T2Space L]

def compare : C(K,L) := c.quotient.lift d.eval (c.factors d)

omit [T2Space L] in
theorem compare_eval (x : D.Domain) : c.compare d (c.eval x) = d.eval x :=
  DFunLike.congr_fun (c.quotient.lift_comp d.eval (c.factors d)) x

theorem back (k : K) : d.compare c (c.compare d k) = k := by
  obtain ⟨x,rfl⟩ := c.onto k
  rw [compare_eval,compare_eval]

def homeo : K ≃ₜ L where
  toFun := c.compare d
  invFun := d.compare c
  left_inv := c.back d
  right_inv := d.back c
  continuous_toFun := (c.compare d).continuous
  continuous_invFun := (d.compare c).continuous

theorem homeo_left (i : ι) (x : D.patch i) : c.homeo d (c.left i x) = d.left i x :=
  c.compare_eval d (.inl ⟨i,x⟩)

theorem homeo_right (x : D.base) : c.homeo d (c.right x) = d.right x :=
  c.compare_eval d (.inr x)

end Cover
end CompactDiagram
end Wormholes.Source.SmoothStack
