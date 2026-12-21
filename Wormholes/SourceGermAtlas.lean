module

public import Wormholes.SourceCompactCover
public import Wormholes.SourceGermTopology

/-!
# Representatives for descent on a fixed compact cover

Each piece of the cover is identified with a subset in an ambient
𝓧-manifold. For each overlap, two germs of 𝓧-preserving local
diffeomorphisms identify it with the corresponding subsets on the
two sides. Their underlying point maps must agree with the given
incidence maps. Keeping these germs retains the identification of
𝓧-structures even if the point maps are constant.

`Atlas.Lift` realizes these data in a global 𝓧-manifold with the
points of K identified. The equation `comm` holds for maps of germs
with all the 𝓧-structure data. See `Lift.project_eq` for uniqueness
of the resulting class over K.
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


structure Atlas (D : CompactDiagram sources ι κ) (N : ι → sources.XManifold) (R : sources.XManifold) where
  patchSet : ∀ i, Set (N i).base.space
  baseSet : Set R.base.space
  first : ∀ i, D.patch i ≃ₜ patchSet i
  second : D.base ≃ₜ baseSet
  fstMap : ∀ j, (germs sources).obj (D.overlap j) ⟶
    (germs sources).obj (onSet (N (D.patchOf j)) (patchSet (D.patchOf j)))
  sndMap : ∀ j, (germs sources).obj (D.overlap j) ⟶ (germs sources).obj (onSet R baseSet)
  fst_val : ∀ j x, point (fstMap j) x = first (D.patchOf j) (D.intoPatch j x)
  snd_val : ∀ j x, point (sndMap j) x = second (D.intoBase j x)

namespace Atlas

variable (a : D.Atlas N R)

abbrev patch (i : ι) := onSet (N i) (a.patchSet i)
abbrev base := onSet R a.baseSet

theorem compact_patch (i : ι) : IsCompact (a.patch i).carrier :=
  isCompact_iff_compactSpace.mpr (a.first i).compactSpace

theorem compact_base : IsCompact a.base.carrier :=
  isCompact_iff_compactSpace.mpr a.second.compactSpace

structure Lift (c : D.Cover K) (m : XManifoldOn sources K) where
  patchMap : ∀ i, germOf (a.patch i) ⟶ germOf (closedGermRep m.data)
  baseMap : germOf a.base ⟶ germOf (closedGermRep m.data)
  left : ∀ i x, point (patchMap i) (a.first i x) = m.identifyPoints (c.left i x)
  right : ∀ y, point baseMap (a.second y) = m.identifyPoints (c.right y)
  comm : ∀ j, a.fstMap j ≫ patchMap (D.patchOf j) = a.sndMap j ≫ baseMap

variable [Finite ι] [Finite κ]

def patches : Pieces a.patch := pieces _ a.compact_patch

def overlaps (D : CompactDiagram sources ι κ) : Pieces D.overlap := pieces _ D.compact

def fst : germOf (overlaps D).apex ⟶ germOf a.patches.apex :=
  (overlaps D).desc (fun j => a.fstMap j ≫ a.patches.leg (D.patchOf j))

def snd : germOf (overlaps D).apex ⟶ germOf a.base :=
  (overlaps D).desc a.sndMap

@[reassoc] theorem leg_fst (j : κ) :
    (overlaps D).leg j ≫ a.fst = a.fstMap j ≫ a.patches.leg (D.patchOf j) :=
  (overlaps D).leg_desc _ j

omit [Finite ι] in
@[reassoc] theorem leg_snd (j : κ) :
    (overlaps D).leg j ≫ a.snd = a.sndMap j :=
  (overlaps D).leg_desc _ j

omit [Finite ι] in
theorem snd_inj : Function.Injective (point a.snd) := by
  apply (overlaps D).desc_inj
  · intro j x y e
    rw [a.snd_val,a.snd_val] at e
    exact D.inj _ (a.second.injective e)
  · intro j k x y e
    rw [a.snd_val,a.snd_val] at e
    exact D.disjoint x y (a.second.injective e)

end Atlas
end CompactDiagram
end Wormholes.Source.SmoothStack
