module

public import Wormholes.SourceOpenCover
public import Wormholes.SourceBinaryPushout
public import Wormholes.SourceStackDescent

/-!
# 𝓧-manifolds and 𝓧-preserving local diffeomorphisms (§3.1)

An object of `sources.XManifold` is a smooth manifold M together with
an 𝓧-structure x on M. Read an arrow (M,x) ⟶ (N,y) as a local
diffeomorphism f and an identification x ≅ f* y. The identification
is part of the arrow even when f is the identity. The arrow is an
𝓧-isomorphism exactly when f is a diffeomorphism (`isIso_iff_base`).

The proof uses two kinds of descent for groupoids of 𝓧-structures.
An ordinary stack gives unique gluing of compatible arrows. For a
sheaf of spaces, `HigherSheaf.pathGroupoids` proves existence on an
overlap. Higher homotopies can prevent uniqueness. The two cases use
the same germs of spacetime. Only the ordinary case uses `glue` below.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

/-- The distinction concerns uniqueness of comparisons on an overlap. -/
inductive DescentLevel
  | ordinary
  | homotopy

def DescentLevel.condition (descentLevel : DescentLevel)
    (F : Pseudofunctor (LocallyDiscrete (Spacetime.{u} smoothModel)ᵒᵖ) Cat.{v',u'}) : Prop :=
  match descentLevel with
  | .ordinary => F.IsStack (Spacetime.site smoothModel)
  | .homotopy => FullDescent F (Spacetime.site smoothModel)

/-- A common language for the two descent arguments. -/
structure SmoothDiagram (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (descentLevel :
    DescentLevel) where
  value : Pseudofunctor (LocallyDiscrete (Spacetime.{u} smoothModel)ᵒᵖ) Cat.{v',u'}
  [groupoids : ∀ X : Spacetime.{u} smoothModel, IsGroupoid (value.obj (.mk (op X)))]
  descent : descentLevel.condition value

attribute [instance] SmoothDiagram.groupoids

-- All five universes are retained to keep the old explicit signatures.
set_option linter.checkUnivs false in
/-- The original stack arguments specialize to ordinary descent. -/
abbrev SmoothStack (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) (descentLevel : DescentLevel :=
    .ordinary) :=
  SmoothDiagram.{u,v,h,v',u'} smoothModel descentLevel

namespace SmoothStack

instance ordinaryDescent (sources : SmoothStack.{u,v,h,v',u'} smoothModel) : sources.value.IsStack
    (Spacetime.site smoothModel) :=
  sources.descent

instance fullDescent {descentLevel : DescentLevel} (sources : SmoothStack.{u,v,h,v',u'} smoothModel
    descentLevel) :
    FullDescent sources.value (Spacetime.site smoothModel) := by
  cases descentLevel
  · exact FullDescent.ofStack
  · exact sources.descent

section
variable {descentLevel : DescentLevel} (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel)

/-- The groupoid of 𝓧-structures on a fixed smooth manifold M. -/
abbrev XStructure (M : Spacetime.{u} smoothModel) := sources.value.obj (.mk (op M))

abbrev pull {M N : Spacetime.{u} smoothModel} (f : M ⟶ N) : sources.XStructure N ⥤ sources.XStructure M :=
  (sources.value.map f.op.toLoc).toFunctor

/-- The category of 𝓧-manifolds over the smooth site of §3.1. -/
abbrev XManifold := sources.value.CoGrothendieck

def withStructure (M : Spacetime.{u} smoothModel) (x : sources.XStructure M) : sources.XManifold := ⟨M,x⟩

/-- Over a fixed diffeomorphism f, 𝓧-isomorphisms are precisely the
identifications x ≅ f* y. This includes automorphisms over the identity. -/
def xIsoOver {M N : Spacetime.{u} smoothModel} (f : M ≅ N) (x : sources.XStructure M)
    (y : sources.XStructure N) :
    (x ≅ (sources.pull f.hom).obj y) ≃
      {g : sources.withStructure M x ≅ sources.withStructure N y //
        (Pseudofunctor.CoGrothendieck.forget sources.value).mapIso g = f} :=
  isoOverEquiv (X := sources.withStructure M x) (Y := sources.withStructure N y) f

end

variable (sources : SmoothStack.{u,v,h,v',u'} smoothModel)
variable (M : Spacetime.{u} smoothModel) (U : Bool → Opens M.space)

local notation "leftInclusion" => M.openInclusion (inf_le_left : U false ⊓ U true ≤ U false)
local notation "rightInclusion" => M.openInclusion (inf_le_right : U false ⊓ U true ≤ U true)

/-- For an ordinary stack, an identification on the overlap determines
a pushout of 𝓧-manifolds, with the given inclusions of both patches. -/
theorem glue (h : U false ⊔ U true = ⊤)
    (x : ∀ i, sources.XStructure (M.openPart (U i)))
    (a : (sources.pull leftInclusion).obj (x false) ≅ (sources.pull rightInclusion).obj (x true)) :
    ∃ (z : sources.XStructure M) (t : ∀ i, x i ⟶ (sources.pull (M.incl (U i))).obj z),
      IsPushout (Binary.leg (F := sources.value) leftInclusion (𝟙 ((sources.pull leftInclusion).obj (x false))))
        (Binary.leg (F := sources.value) rightInclusion a.hom)
        (Binary.leg (F := sources.value) (M.incl (U false)) (t false))
        (Binary.leg (F := sources.value) (M.incl (U true)) (t true)) :=
  Binary.glued_pushout (F := sources.value) (X := fun i => M.openPart (U i))
    (f := fun i => M.incl (U i)) (M.openPart_pullback _ _) (M.openCover_mem_site U h)
    x _ (𝟙 _) a.hom (M.openPart_pushout _ _ h)

end SmoothStack

end Wormholes.Source
