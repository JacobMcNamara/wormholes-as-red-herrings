module

public import WStar.Category
public import WStar.Duality

/-!
# Specified preduals on a W*-category

The choice of hom preduals records which maps are normal. We use
separate normality of composition, without choosing any representations
on Hilbert spaces. Orthogonal resolutions and approximate identities
give separating families of precomposition tests.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped Topology

namespace WStar

universe v u w

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)]

/-- Chosen hom preduals with separately weak-star continuous composition. -/
structure Presentation where
  hom : ∀ X Y : C, Duality.{v} (X ⟶ Y)
  precomp : ∀ {X Y Z : C} (f : X ⟶ Y), (hom Y Z).Normal (hom X Z) (fun g => f ≫ g)
  postcomp : ∀ {X Y Z : C} (g : Y ⟶ Z), (hom X Y).Normal (hom X Z) (fun f => f ≫ g)

namespace Presentation

variable {C} (preduals : Presentation C)

include preduals in
theorem category [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [CStarCategory C] : WStarCategory C where
  exists_predual X Y := ⟨(preduals.hom X Y).pre, inferInstance, inferInstance, inferInstance,
    (preduals.hom X Y).eval, (preduals.hom X Y).norm_eval⟩

variable {X Y Z : C}

abbrev weak (f : X ⟶ Y) : WeakDual ℂ (preduals.hom X Y).pre := (preduals.hom X Y).weak f

theorem weak_injective : Function.Injective (fun f : X ⟶ Y => preduals.weak f) :=
  (preduals.hom X Y).weak.injective

theorem ext_of_approx {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → (X ⟶ X)}
    (hp : Tendsto (fun i => preduals.weak (p i)) l (𝓝 (preduals.weak (𝟙 X)))) {f g : X ⟶ Y}
    (h : ∀ i, p i ≫ f = p i ≫ g) : f = g := by
  apply preduals.weak_injective
  have hf := (preduals.postcomp f).tendsto hp
  have hg := (preduals.postcomp g).tendsto hp
  simp only [Category.id_comp, h] at hf hg
  exact tendsto_nhds_unique hf hg

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Norm A] (a : Duality.{w} A)

/-- A matrix of normal composites with jointly detecting incoming arrows
suffices to prove that a bounded linear family of arrows is normal. -/
theorem normal_of_precomp {ι : Type*} {V : ι → C}
    (f : A →ₗ[ℂ] (X ⟶ Y)) {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖)
    (p : ∀ i, V i ⟶ X) (hp : ∀ y : X ⟶ Y, (∀ i, p i ≫ y = 0) → y = 0)
    (h : ∀ i, a.Normal (preduals.hom (V i) Y) (fun x => p i ≫ f x)) :
    a.Normal (preduals.hom X Y) f :=
  a.normal_of_family (preduals.hom X Y) (fun i => preduals.hom (V i) Y) f hf
    (fun i => Linear.leftComp ℂ Y (p i)) (fun i => preduals.precomp (p i)) hp h

theorem normal_of_postcomp {ι : Type*} {V : ι → C}
    (f : A →ₗ[ℂ] (X ⟶ Y)) {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖)
    (p : ∀ i, Y ⟶ V i) (hp : ∀ y : X ⟶ Y, (∀ i, y ≫ p i = 0) → y = 0)
    (h : ∀ i, a.Normal (preduals.hom X (V i)) (fun x => f x ≫ p i)) :
    a.Normal (preduals.hom X Y) f :=
  a.normal_of_family (preduals.hom X Y) (fun i => preduals.hom X (V i)) f hf
    (fun i => Linear.rightComp ℂ X (p i)) (fun i => preduals.postcomp (p i)) hp h

theorem normal_of_approx {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → (X ⟶ X)}
    (hp : Tendsto (fun i => preduals.weak (p i)) l (𝓝 (preduals.weak (𝟙 X))))
    (f : A →ₗ[ℂ] (X ⟶ Y)) {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖)
    (h : ∀ i, a.Normal (preduals.hom X Y) (fun x => p i ≫ f x)) :
    a.Normal (preduals.hom X Y) f := by
  apply preduals.normal_of_precomp a f hf (V := fun _ => X) p _ h
  intro y hy
  exact preduals.ext_of_approx hp (fun i => (hy i).trans Limits.comp_zero.symm)

end Presentation

end WStar
