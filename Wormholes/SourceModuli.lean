module

public import Wormholes.SourceStack
public import Wormholes.GeometricAmplitude

/-!
# The moduli space of closed 𝓧-manifolds (§4.1)

Form the disjoint union of the spaces of 𝓧-structures on closed
manifolds M, then take the quotient by 𝓧-isomorphism. By `classOf_eq`
the relation allows a diffeomorphism f : M ≅ N and an identification
of x with f* y. For the path groupoids of 𝓧 this identification is
a homotopy class of paths relative to the endpoints.

`continuous_on_closedIsoClasses` concerns the scalar function ζ. It
uses only invariance and continuity on each fixed M. The continuity
of descent needed for gluing in Proposition B.4 concerns families
of 𝓧-structures and their identifications, see `SourceContinuousDescent`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open GeometricAmplitude
open scoped Topology

/-- Use the boundaryless model for closed manifolds. -/
abbrev CompactBase (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) :=
  {M : Spacetime.{u} smoothModel // CompactSpace M.space}

namespace SmoothStack

variable (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel)

/-- An 𝓧-structure x on a fixed closed manifold M. -/
abbrev XStructureOnClosed (M : CompactBase.{u} smoothModel) := sources.XStructure M.val

/-- A closed 𝓧-manifold (M,x), before taking isomorphism classes. -/
abbrev ClosedXManifold := Σ M : CompactBase.{u} smoothModel, sources.XStructureOnClosed M

def underlying (m : sources.ClosedXManifold) : sources.XManifold := sources.withStructure m.1.val m.2

def related : Setoid sources.ClosedXManifold where
  r m n := Nonempty (sources.underlying m ≅ sources.underlying n)
  iseqv := {
    refl := fun _ => ⟨Iso.refl _⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨d⟩ => ⟨e ≪≫ d⟩ }

/-- A point of the moduli space, the 𝓧-isomorphism class of (M,x). -/
def ClosedIsoClass := Quotient sources.related

def classOf (M : CompactBase.{u} smoothModel) (x : sources.XStructureOnClosed M) : sources.ClosedIsoClass :=
  Quotient.mk sources.related ⟨M,x⟩

theorem onto : Function.Surjective (evaluation sources.classOf) := by
  intro m
  exact Quotient.exists_rep (s := sources.related) m

theorem classOf_eq (M N : CompactBase.{u} smoothModel) (x : sources.XStructureOnClosed M)
    (y : sources.XStructureOnClosed N) :
    sources.classOf M x = sources.classOf N y ↔
      ∃ f : M.val ≅ N.val, Nonempty (x ≅ (sources.pull f.hom).obj y) := by
  change (Quotient.mk sources.related ⟨M,x⟩ = Quotient.mk sources.related ⟨N,y⟩) ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨e⟩
    let f := (Pseudofunctor.CoGrothendieck.forget sources.value).mapIso e
    exact ⟨f, ⟨(sources.xIsoOver f x y).symm ⟨e,rfl⟩⟩⟩
  · rintro ⟨f,⟨a⟩⟩
    exact ⟨((sources.xIsoOver f x y) a).val⟩

/-- The topology on the 𝓧-structures on each fixed compact
boundaryless manifold (§3.1). The proof for ζ below needs only
the topology. Separability is used elsewhere. -/
structure XStructureTopology where
  onStructures : ∀ M, TopologicalSpace (sources.XStructureOnClosed M)
  separable : ∀ M, @SeparableSpace (sources.XStructureOnClosed M) (onStructures M)

variable {sources}

/-- Axiom 4.1 invariance is exactly the datum needed for a family of
scalars to be constant on the fibers of the class map. -/
theorem invariance_iff {Y : Type*} (ζ : ∀ M, sources.XStructureOnClosed M → Y) :
    ConstantOnClasses sources.classOf ζ ↔
      ∀ M N (x : sources.XStructureOnClosed M) (y : sources.XStructureOnClosed N) (f : M.val ≅ N.val),
        (x ≅ (sources.pull f.hom).obj y) → ζ M x = ζ N y := by
  constructor
  · exact fun h M N x y f a => h M N x y ((sources.classOf_eq M N x y).mpr ⟨f,⟨a⟩⟩)
  · intro h M N x y e
    obtain ⟨f,⟨a⟩⟩ := (sources.classOf_eq M N x y).mp e
    exact h M N x y f a

/-- For any target Y, an invariant family continuous on every
𝓧(M) defines a unique continuous map on the quotient. -/
theorem continuous_on_closedIsoClasses {Y : Type*} [TopologicalSpace Y] (structureTopology :
    sources.XStructureTopology)
    (ζ : ∀ M, sources.XStructureOnClosed M → Y)
    (hi : ∀ M N (x : sources.XStructureOnClosed M) (y : sources.XStructureOnClosed N) (f : M.val ≅ N.val),
      (x ≅ (sources.pull f.hom).obj y) → ζ M x = ζ N y)
    (hc : ∀ M, Continuous[structureTopology.onStructures M, inferInstance] (ζ M)) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ∃! Z : sources.ClosedIsoClass → Y, Continuous Z ∧ ∀ M x, Z (sources.classOf M x) = ζ M x := by
  let _ := structureTopology.onStructures
  let _ := finalTopology sources.classOf
  have h := (invariance_iff ζ).mpr hi
  exact ⟨descend sources.classOf sources.onto ζ,
    ⟨continuous_descend sources.classOf sources.onto ζ h hc, descend_apply sources.classOf sources.onto ζ h⟩,
    fun Z hz => descend_unique sources.classOf sources.onto ζ h Z hz.2⟩

end SmoothStack

end Wormholes.Source
