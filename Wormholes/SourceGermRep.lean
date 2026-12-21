module

public import Wormholes.SourceCartesian
public import Wormholes.SourceOpenEmbedding
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# Representatives of germs of spacetime (§3.1)

To take the germ of a spacetime N along B we start with a pair
(N,B), where B is a subset of the ambient 𝓧-manifold N. This is
`GermRep`. A morphism is an 𝓧-preserving local diffeomorphism taking
the specified subset of the domain into that of the codomain.

Restricting N to a smaller neighborhood of B gives an example of
`shrink`. More generally we use any open embedding identifying the
two subsets. Inverting these maps in `SourceGerm` leaves just the
germ of spacetime along B.

The same construction works along any subset, including a compact
region, all of N or the empty set. Compactness enters when choosing
neighborhoods of several pieces simultaneously.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

/-- An ambient 𝓧-manifold together with a distinguished subset.
The subset need not be a submanifold. -/
structure GermRep (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) where
  ambient : sources.XManifold
  carrier : Set ambient.base.space

namespace GermRep

variable {X Y Z T : sources.GermRep}

/-- An 𝓧-preserving local diffeomorphism of ambient manifolds
that maps the distinguished subset into the other subset. -/
structure Hom (X Y : sources.GermRep) where
  arrow : X.ambient ⟶ Y.ambient
  valid : Set.MapsTo arrow.base.toFun X.carrier Y.carrier

@[ext] theorem Hom.ext {f g : Hom X Y} (e : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  congr

instance category (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) : Category sources.GermRep where
  Hom := Hom
  id X := ⟨𝟙 X.ambient, fun _ hx => hx⟩
  comp f g := ⟨f.arrow ≫ g.arrow, fun _ hx => g.valid (f.valid hx)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

theorem hom_ext {f g : X ⟶ Y} (e : f.arrow = g.arrow) : f = g := Hom.ext e

@[simp] theorem comp_arrow (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).arrow = f.arrow ≫ g.arrow := rfl

@[simp] theorem id_arrow (X : sources.GermRep) : (𝟙 X : X ⟶ X).arrow = 𝟙 X.ambient := rfl

/-- An open embedding identifying the distinguished subsets.
Injectivity suffices for the embedding because the underlying
map is already a local diffeomorphism. -/
def shrink (sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel) : MorphismProperty sources.GermRep :=
  fun X Y f => Function.Injective f.arrow.base.toFun ∧
    Set.SurjOn f.arrow.base.toFun X.carrier Y.carrier

theorem mono_of_injective (f : X ⟶ Y) (h : Function.Injective f.arrow.base.toFun) :
    Mono f where
  right_cancellation {Z} g k e := by
    let _ := Spacetime.mono_of_injective f.arrow.base h
    let _ := mono_of_base f.arrow
    exact hom_ext ((cancel_mono f.arrow).mp (congrArg Hom.arrow e))

theorem mem_of_shrink (f : X ⟶ Y) (hf : shrink sources f)
    {x : X.ambient.base.space} (hx : f.arrow.base x ∈ Y.carrier) : x ∈ X.carrier := by
  obtain ⟨y,hy,e⟩ := hf.2 hx
  exact hf.1 e ▸ hy

/-- A restriction of the ambient 𝓧-manifold to an open set. -/
def patch (X : sources.GermRep) (U : Opens X.ambient.base.space) : sources.GermRep :=
  ⟨sources.withStructure (X.ambient.base.openPart U) ((sources.pull (X.ambient.base.incl U)).obj
    X.ambient.fiber),
    Subtype.val ⁻¹' X.carrier⟩

def incl (X : sources.GermRep) (U : Opens X.ambient.base.space) : X.patch U ⟶ X :=
  ⟨Pseudofunctor.CoGrothendieck.cartesianLift (F := sources.value)
    X.ambient.fiber (X.ambient.base.incl U),fun _ hx => hx⟩

@[simp] theorem incl_base (X : sources.GermRep) (U : Opens X.ambient.base.space) :
    (X.incl U).arrow.base = X.ambient.base.incl U := rfl

theorem incl_shrink (X : sources.GermRep) (U : Opens X.ambient.base.space)
    (h : X.carrier ⊆ U) : shrink sources (X.incl U) :=
  ⟨Subtype.val_injective, fun y hy => ⟨⟨y,h hy⟩,hy,rfl⟩⟩

instance incl_mono (X : sources.GermRep) (U : Opens X.ambient.base.space) : Mono (X.incl U) :=
  mono_of_injective _ Subtype.val_injective

/-- If the image of f lies in the image of a shrinking s, then f
factors uniquely through s. The factor automatically maps the specified
subset of X into that of Y. -/
theorem factor (f : X ⟶ Z) (s : Y ⟶ Z) (hs : shrink sources s)
    (h : ∀ x, f.arrow.base x ∈ Set.range s.arrow.base.toFun) :
    ∃! l : X ⟶ Y, l ≫ s = f := by
  obtain ⟨k,hk⟩ := Spacetime.lift_of_range s.arrow.base hs.1 f.arrow.base h
  obtain ⟨a,⟨_,ha⟩,_⟩ := factor_base f.arrow s.arrow k hk
  have hv : Set.MapsTo a.base.toFun X.carrier Y.carrier := by
    intro x hx
    apply mem_of_shrink s hs
    change (a ≫ s.arrow).base x ∈ _
    rw [ha]
    exact f.valid hx
  let _ := mono_of_injective s hs.1
  exact ⟨⟨a,hv⟩, hom_ext ha, fun _ e => (cancel_mono s).mp (e.trans (hom_ext ha).symm)⟩

end GermRep

end Wormholes.Source.SmoothStack
