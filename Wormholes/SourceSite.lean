module

public import Wormholes.GermSpacetime
public import Wormholes.GermSpacetimeClopen
public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# The smooth site for local source data

Objects are Hausdorff second countable smooth manifolds of a fixed
model. Arrows are smooth local diffeomorphisms. A sieve is covering
when its images cover every point, equivalently when it contains the
inclusions of an open cover. A local inverse supplies the refinement
needed for base change.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory Set TopologicalSpace
open scoped Manifold ContDiff

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

/-- Smooth local diffeomorphisms of spacetimes. -/
structure Hom (X Y : Spacetime.{u} smoothModel) where
  toFun : X.space → Y.space
  etale : IsLocalDiffeomorph smoothModel smoothModel ∞ toFun

variable {X Y Z : Spacetime.{u} smoothModel}

@[ext] theorem Hom.ext {f g : Hom X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

instance category (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) : Category.{u}
    (Spacetime.{u} smoothModel) where
  Hom := Hom
  id X := ⟨id, (Diffeomorph.refl smoothModel X.space ∞).isLocalDiffeomorph⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun x => (f.etale x).comp smoothModel _ (g.etale _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : CoeFun (X ⟶ Y) (fun _ => X.space → Y.space) := ⟨Hom.toFun⟩

theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := Hom.ext h

@[simp] theorem id_apply (x : X.space) : (𝟙 X : X ⟶ X) x = x := rfl

@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.space) :
    (f ≫ g) x = g (f x) := rfl

theorem Hom.continuous (f : X ⟶ Y) : Continuous (f : X.space → Y.space) :=
  f.etale.contMDiff.continuous

def openPart (X : Spacetime.{u} smoothModel) (U : Opens X.space) : Spacetime.{u} smoothModel where
  space := U

def incl (X : Spacetime.{u} smoothModel) (U : Opens X.space) : openPart X U ⟶ X :=
  ⟨Subtype.val, etale_subtype_val smoothModel U⟩

@[simp] theorem incl_apply (U : Opens X.space) (x : U) : incl X U x = x.val := rfl

/-- Near a point with common image, the second map factors through the
first using the inverse branch at the specified point of the first. -/
theorem local_factor (f : Z ⟶ X) (g : Y ⟶ X) {z : Z.space} {y : Y.space}
    (h : f z = g y) :
    ∃ U : Opens Y.space, y ∈ U ∧ ∃ k : openPart Y U ⟶ Z, k ≫ f = incl Y U ≫ g := by
  let a := f.etale z
  let U : Opens Y.space := ⟨g ⁻¹' a.localInverse.source,
    a.localInverse_open_source.preimage g.continuous⟩
  have hy : y ∈ U := by
    change g y ∈ a.localInverse.source
    rw [← h]
    exact a.localInverse_mem_source
  let k : openPart Y U ⟶ Z := {
    toFun := a.localInverse ∘ (incl Y U ≫ g).toFun
    etale := fun x => ((incl Y U ≫ g).etale x).comp smoothModel _
      (a.localInverse.isLocalDiffeomorphAt smoothModel smoothModel ∞ x.property) }
  exact ⟨U, hy, k, hom_ext fun x => a.localInverse_right_inv x.property⟩

def JointlySurjective (S : Sieve X) : Prop :=
  ∀ x : X.space, ∃ (Y : Spacetime.{u} smoothModel) (f : Y ⟶ X), S f ∧ ∃ y : Y.space, f y = x

/-- The Grothendieck topology of jointly surjective sieves. -/
def site (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace) : GrothendieckTopology (Spacetime.{u}
    smoothModel) where
  sieves _ := {S | JointlySurjective S}
  top_mem' X x := ⟨X, 𝟙 X, trivial, x, rfl⟩
  pullback_stable' := by
    intro X Y S g hs y
    obtain ⟨Z, f, hf, z, hz⟩ := hs (g y)
    obtain ⟨U, hy, k, h⟩ := local_factor f g hz
    have hv : S (incl Y U ≫ g) := h ▸ S.downward_closed hf k
    exact ⟨openPart Y U, incl Y U, hv, ⟨y, hy⟩, rfl⟩
  transitive' := by
    intro X S hs T h x
    obtain ⟨Y, f, hf, y, rfl⟩ := hs x
    obtain ⟨Z, g, hg, z, hz⟩ := h hf y
    exact ⟨Z, g ≫ f, hg, z, congrArg f.toFun hz⟩

theorem mem_site_iff (S : Sieve X) :
    S ∈ site smoothModel X ↔ ∀ x : X.space, ∃ (Y : Spacetime.{u} smoothModel) (f : Y ⟶ X),
      S f ∧ ∃ y : Y.space, f y = x := Iff.rfl

theorem mem_site_iff_opens (S : Sieve X) :
    S ∈ site smoothModel X ↔ ∀ x : X.space, ∃ U : Opens X.space, x ∈ U ∧ S (incl X U) := by
  constructor
  · intro hs x
    obtain ⟨Z, f, hf, z, hz⟩ := (mem_site_iff S).mp hs x
    obtain ⟨U, hx, k, h⟩ := local_factor f (𝟙 X) hz
    rw [Category.comp_id] at h
    exact ⟨U, hx, h ▸ S.downward_closed hf k⟩
  · intro hs
    apply (mem_site_iff S).mpr
    intro x
    obtain ⟨U, hx, hu⟩ := hs x
    exact ⟨openPart X U, incl X U, hu, ⟨x, hx⟩, rfl⟩

end Wormholes.Spatial.Germ.Spacetime
