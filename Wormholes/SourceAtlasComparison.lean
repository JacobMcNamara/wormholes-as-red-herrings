module

public import Wormholes.SourceGermAtlas

/-!
# Effectivity is independent of the descent witness

An atlas on a fixed cover determines its global 𝓧-structure up to 𝓧-isomorphism
over the named points. The comparison uses homotopy descent for the
given transitions. It need not be unique.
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

local notation "germOf" => Functor.obj (germs sources)


namespace CompactDiagram

variable {ι κ : Type w} {D : CompactDiagram sources ι κ} {N : ι → sources.XManifold} {R : sources.XManifold}
  {K : Type u} [TopologicalSpace K]


namespace Atlas.Lift

variable {a : D.Atlas N R} {c : D.Cover K} {m n : XManifoldOn sources K}
  (u : a.Lift c m) (v : a.Lift c n)

theorem inj : Function.Injective (point u.baseMap) := by
  intro x y e
  obtain ⟨x,rfl⟩ := a.second.surjective x
  obtain ⟨y,rfl⟩ := a.second.surjective y
  rw [u.right,u.right] at e
  exact congrArg a.second (c.right_inj (m.identifyPoints.injective e))

variable [Finite ι]

def firstMap : germOf a.patches.apex ⟶ germOf (closedGermRep m.data) := a.patches.desc u.patchMap

@[reassoc] theorem leg_firstMap (i : ι) :
    a.patches.leg i ≫ u.firstMap = u.patchMap i := a.patches.leg_desc _ i

theorem left_val (i : ι) (x : D.patch i) :
    point u.firstMap (point (a.patches.leg i) (a.first i x)) = m.identifyPoints (c.left i x) := by
  rw [← point_comp,u.leg_firstMap,u.left]

theorem left_inj : Function.Injective (point u.firstMap) := by
  apply a.patches.desc_inj
  · intro i x y e
    obtain ⟨x,rfl⟩ := (a.first i).surjective x
    obtain ⟨y,rfl⟩ := (a.first i).surjective y
    rw [u.left,u.left] at e
    exact congrArg (a.first i) (c.left_inj _ (m.identifyPoints.injective e))
  · intro i j x y e
    obtain ⟨x,rfl⟩ := (a.first i).surjective x
    obtain ⟨y,rfl⟩ := (a.first j).surjective y
    rw [u.left,u.left] at e
    exact c.index x y (m.identifyPoints.injective e)

variable [Finite κ]

theorem commutes : a.fst ≫ u.firstMap = a.snd ≫ u.baseMap := by
  apply (overlaps D).ext
  intro j
  rw [a.leg_fst_assoc,a.leg_snd_assoc,u.leg_firstMap,u.comm]

include u in
theorem fst_inj : Function.Injective (point a.fst) := by
  intro x y e
  have f := congrArg (point u.firstMap) e
  rw [← point_comp,← point_comp,u.commutes,point_comp,point_comp] at f
  exact a.snd_inj (u.inj f)

theorem gluedRegions : GluedRegions a.fst a.snd u.firstMap u.baseMap := by
  refine GluedRegions.of_points u.commutes (overlaps D).compact a.patches.compact a.compact_base
    u.fst_inj u.left_inj u.inj ?_ ?_
  · intro t
    obtain ⟨k,rfl⟩ := m.identifyPoints.surjective t
    rcases c.covers k with ⟨i,x,rfl⟩|⟨y,rfl⟩
    · exact Or.inl ⟨_,u.left_val i x⟩
    · exact Or.inr ⟨_,u.right y⟩
  · intro x y e
    obtain ⟨i,x,rfl⟩ := a.patches.cover x
    obtain ⟨x,rfl⟩ := (a.first i).surjective x
    obtain ⟨y,rfl⟩ := a.second.surjective y
    rw [u.left_val,u.right] at e
    obtain ⟨j,z,rfl⟩ := c.exact_on_overlap _ _ _ (m.identifyPoints.injective e)
    refine ⟨point ((overlaps D).leg j) z,u.left_inj ?_,?_⟩
    · rw [← point_comp,u.commutes,point_comp,← point_comp _ a.snd,a.leg_snd,
        a.snd_val,u.right,u.left_val,e]
    · rw [← point_comp,a.leg_snd,a.snd_val]

include u v in
theorem project_eq : m.project = n.project := by
  obtain ⟨e,hl,hr⟩ := u.gluedRegions.comparison v.gluedRegions (fullGerm_compact m.data)
  apply XManifoldOn.project_eq.mpr
  refine ⟨e,fun k => ?_⟩
  rcases c.covers k with ⟨i,x,rfl⟩|⟨y,rfl⟩
  · rw [← u.left_val,← point_comp,hl,v.left_val]
  · rw [← u.right,← point_comp,hr,v.right]

end Atlas.Lift
end CompactDiagram
end Wormholes.Source.SmoothStack
