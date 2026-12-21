module

public import Wormholes.SourceStructurePaths
public import Wormholes.SourceContinuousDescent
public import Wormholes.SourceZeta

/-!
# Topologies on 𝓧-structures and their identifications (§3.1)

Three uses of “topology” enter the statement.

* Open covers specify the sheaf condition on the smooth site.
* The spaces representing the homotopy types 𝓧(M) supply paths
  and homotopies of 𝓧-structures.
* `Variation.onSections` is the chosen topology on the set of
  𝓧-structures. Axiom 4.4 refers to this topology with M fixed.
  It can differ from the topology used to model the homotopy type.

The paper assumes separability for compact M. To state the continuity
of gluing used in the proof of Proposition B.4, Lean also records how
identifications vary (`StructurePathTopology`) and requires continuous
descent on fixed compact covers (`SourceTopology.descent`). This
compatibility is an explicit geometric hypothesis. The sheaf condition
and separability alone do not imply it.

The continuity of local time translations is a condition on the
chosen symmetry of each germ in §3.2.1. It is stated separately in
`UnitaryGeometry`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HigherSheaf

open CategoryTheory Opposite
open Wormholes.Spatial.Germ
open Coherent
open scoped Topology


universe u v h r
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

universe w
open TopologicalSpace SmoothStack SmoothStack.GermRep SmoothStack.GermRep.Bordism
variable (X : HigherSheaf.{u,v,h,r} smoothModel)

/-- A compact boundaryless manifold M with x ∈ 𝓧(M), before
passing to an 𝓧-isomorphism class. Axiom 4.1 concerns these pairs. -/
abbrev Closed := Σ M : CompactBase.{u} smoothModel, X.Structures M.val

/-- Changing to path groupoids keeps the pairs (M,x) unchanged.
Only the way we describe their identifications changes. -/
def presentation : X.Closed ≃ X.pathGroupoids.ClosedXManifold where
  toFun m := ⟨m.1,(X.structuresEquiv m.1.val).symm m.2⟩
  invFun m := ⟨m.1,X.structuresEquiv m.1.val m.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same ζ with M and its 𝓧-structure as separate arguments. -/
def zetaOnPathGroupoids (ζ : X.Closed → ℂ) (m : CompactBase.{u} smoothModel)
    (x : X.pathGroupoids.XStructureOnClosed m) :=
  ζ ⟨m,X.structuresEquiv m.val x⟩

theorem zetaOnPathGroupoids_apply (ζ : X.Closed → ℂ) (m : X.Closed) :
    X.zetaOnPathGroupoids ζ (X.presentation m).1 (X.presentation m).2 = ζ m := rfl

def empty : X.Closed := X.presentation.symm X.pathGroupoids.emptyPresentation

def union (m n : X.Closed) : X.Closed :=
  X.presentation.symm (X.pathGroupoids.sumPresentation (X.presentation m) (X.presentation n))

def conjugate (K : X.pathGroupoids.Conjugation) (m : X.Closed) : X.Closed :=
  X.presentation.symm (K.onPresentation (X.presentation m))

theorem class_empty : X.classOf X.empty.1 X.empty.2 = 1 := rfl

theorem class_union (m n : X.Closed) : X.classOf (X.union m n).1 (X.union m n).2 =
    X.classOf m.1 m.2 * X.classOf n.1 n.2 :=
  X.pathGroupoids.classOf_mul (X.presentation m) (X.presentation n)

theorem class_conjugate (K : X.pathGroupoids.Conjugation) (m : X.Closed) :
    X.classOf (X.conjugate K m).1 (X.conjugate K m).2 = K.onClasses (X.classOf m.1 m.2) := rfl

/-- Topologies on 𝓧(M) and on the identifications in 𝓧. Separability is
required here only when M is compact without boundary (`CompactBase`).
The conditions on time translations and descent are stated separately. -/
structure Variation where
  onSections : ∀ M, TopologicalSpace (X.Structures M)
  separable : ∀ M : CompactBase.{u} smoothModel, @SeparableSpace (X.Structures M.val) (onSections M.val)
  identifications : X.StructurePathTopology

variable {X}

theorem separable_induced {Y Z : Type*} (e : Y ≃ Z) (t : TopologicalSpace Z)
    (hs : @SeparableSpace Z t) : @SeparableSpace Y (TopologicalSpace.induced e t) := by
  let _ := t
  let _ := hs
  let _ := TopologicalSpace.induced e t
  exact e.symm.surjective.denseRange.separableSpace
    (e.toHomeomorphOfIsInducing ⟨rfl⟩).symm.continuous

namespace Variation

variable (variation : X.Variation)

def maps : X.pathGroupoids.XLocalDiffeomorphTopology := variation.identifications.maps

/-- Use the same topologies on 𝓧(M) for closed M when passing to
the path groupoids. `continuous_iff` verifies Axiom 4.4 in either description. -/
def structureTopology : X.pathGroupoids.XStructureTopology where
  onStructures M := TopologicalSpace.induced (X.structuresEquiv M.val) (variation.onSections M.val)
  separable M := separable_induced _ _ (variation.separable M)

theorem continuous_iff (M : CompactBase.{u} smoothModel) (ζ : X.Closed → ℂ) :
    Continuous[variation.structureTopology.onStructures M,inferInstance] (X.zetaOnPathGroupoids ζ M) ↔
      Continuous[variation.onSections M.val,inferInstance] (fun x => ζ ⟨M,x⟩) := by
  let _ := variation.onSections M.val
  let _ := variation.structureTopology.onStructures M
  let e := (X.structuresEquiv M.val).toHomeomorphOfIsInducing ⟨rfl⟩
  exact ⟨fun h => h.comp e.symm.continuous,fun h => h.comp e.continuous⟩

end Variation

/-- The chosen topologies with continuity from effective local data
to the global 𝓧-isomorphism class over a fixed compact space K.
This condition can be stated before selecting any spatial manifold. -/
structure SourceTopology (X : HigherSheaf.{u,v,h,r} smoothModel) extends X.Variation where
  descent : toVariation.structureTopology.ContinuousDescent.{u,v,h,r,r,w} toVariation.maps

end Wormholes.Source.HigherSheaf
