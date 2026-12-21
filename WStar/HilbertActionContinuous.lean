module

public import WStar.HilbertSymmetry
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Continuity of unitary actions on a normal completion
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Topology

namespace WStar.Generates

universe w h
variable {A C : Type*} [Category* A] [Category* C]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {I : A ⥤ C} {preduals : Presentation C}
  {H : C ⥤ HilbertCat.{0,h} ℂ} [H.Additive] [H.PreservesDagger]
  (gen : Generates.{w} I) (n : preduals.Normal Hilbert.presentation H)

include gen n

theorem dense_range (X : C) :
    Dense (Submodule.span ℂ {z : H.obj X |
      ∃ Y, ∃ f : I.obj Y ⟶ X, ∃ x, H.map f x = z} : Set (H.obj X)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply eq_bot_iff.mpr
  intro z hz
  rw [Submodule.mem_bot]
  obtain ⟨R⟩ := gen X
  let a : H.obj X ⟶ H.obj X := (innerSL ℂ z).smulRight z
  have ha : a = 0 := by
    apply R.hom_ext n
    intro i
    rw [Limits.comp_zero]
    apply ContinuousLinearMap.ext
    intro x
    let f := R.inclusion i ≫ dagger R.isometry
    change inner ℂ z (H.map f x) • z = 0
    have he : inner ℂ (H.map f x) z = 0 :=
      (Submodule.mem_orthogonal _ z).mp hz _ (Submodule.subset_span ⟨_,f,x,rfl⟩)
    rw [inner_eq_zero_symm.mpr he, zero_smul]
  have h : inner ℂ z z • z = 0 := congrArg (fun u : H.obj X ⟶ H.obj X => u z) ha
  exact (smul_eq_zero.mp h).elim (fun h => inner_self_eq_zero.mp h) id

theorem continuous_action {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : ∀ X : C, G →* ((H.obj X) ≃ₗᵢ[ℂ] H.obj X))
    (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, H.map f (ρ X k x) = ρ Y k (H.map f x))
    (cont : ∀ Y x, Continuous (fun k => ρ (I.obj Y) k x))
    (X : C) (x : H.obj X) : Continuous (fun k => ρ X k x) := by
  rw [continuous_iff_continuousAt]
  intro k
  have he : Equicontinuous (fun l : G => fun z : H.obj X => ρ X l z) :=
    (LipschitzWith.uniformEquicontinuous _ 1 fun l => (ρ X l).isometry.lipschitzWith).equicontinuous
  have hc := he.isClosed_setOfPred_tendsto (l := 𝓝 k) (ρ X k).continuous
  refine hc.closure_subset_iff.mpr ?_ (gen.dense_range n X x)
  intro y hy
  suffices Continuous (fun l => ρ X l y) from this.continuousAt
  change y ∈ Submodule.span ℂ {z : H.obj X | ∃ Y, ∃ f : I.obj Y ⟶ X, ∃ x, H.map f x = z} at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨Y,f,z,rfl⟩ := hy
    simp only [← nat f]
    exact (H.map f).continuous.comp (cont Y z)
  | zero => simp only [map_zero]; exact continuous_const
  | add y z _ _ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | smul c y _ h =>
    simp only [map_smul]
    exact h.const_smul _

end WStar.Generates

namespace WStar.Extension

universe w h

variable {A C : Type*} [Category* A] [Category* C]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C]
  [DaggerCategory A] [DaggerCategory C]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {F : A ⥤ HilbertCat.{0,h} ℂ} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  {preduals : Presentation C}
  (E : Extension preduals Hilbert.presentation I F) (gen : Generates.{w} I)
  {G : Type*} [Group G] (ρ : ∀ X : A, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
  (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))

set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 60000

theorem continuous_liftedAction [TopologicalSpace G]
    (cont : ∀ X x, Continuous (fun k => ρ X k x))
    (X : C) (x : E.functor.obj X) :
    Continuous fun k => E.liftedAction gen ρ nat X k x := by
  refine gen.continuous_action E.normal (E.liftedAction gen ρ nat)
    (E.liftedAction_natural gen ρ nat) ?_ X x
  intro Y y
  obtain ⟨z,rfl⟩ := (E.restrictionUnitary Y).surjective y
  simp only [E.restriction_intertwines]
  exact (E.restrictionUnitary Y).continuous.comp (cont Y z)

end WStar.Extension
