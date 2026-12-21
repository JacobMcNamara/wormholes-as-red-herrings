module

public import WStar.NormalHilbert
public import WStar.HilbertPresentation

/-!
# Testing weak-star continuity by matrix coefficients

Let f ∶ A → B(X, Y) be a bounded linear map. For normality of f
it suffices to test weak-star continuity of u ↦ ⟨y, f(u)x⟩ for
all y ∈ Y and x in a family spanning a dense subspace of X. The
bound in the proof is the operator norm bound for f.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.Hilbert

universe v

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Norm A]
  {X Y : HilbertCat.{0,v} ℂ} {I : Type*}

/-- Detect operators by precomposition with rank-one maps. -/
theorem normal_of_dense_vectors (a : Duality A) (f : A →ₗ[ℂ] (X ⟶ Y))
    {M : ℝ} (hb : ∀ u, ‖f u‖ ≤ M * ‖u‖)
    (x : I → X) (hd : (Submodule.span ℂ (Set.range x)).topologicalClosure = ⊤)
    (h : ∀ i (y : Y), Continuous fun φ => inner ℂ y (f (a.weak.symm φ) (x i))) :
    a.Normal (duality X Y) f := by
  let p (i : I) : X ⟶ X := (innerSL ℂ (x i)).smulRight (x i)
  refine presentation.normal_of_precomp a f hb (V := fun _ : I => X) p ?_ ?_
  · intro g hg
    change (g : X →L[ℂ] Y) = (0 : X →L[ℂ] Y)
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hd)
    rintro _ ⟨i,rfl⟩
    have he : g (inner ℂ (x i) (x i) • x i) = 0 := congrArg (fun k : X ⟶ Y => k (x i)) (hg i)
    rw [map_smul] at he
    rcases smul_eq_zero.mp he with hi|hi
    · rw [inner_self_eq_zero.mp hi, map_zero, map_zero]
    · exact hi
  · intro i
    let k := ContinuousLinearMap.smulRightL ℂ X Y (innerSL ℂ (x i))
    have he : (fun u => p i ≫ f u) = (fun u => k (f u (x i))) := by
      funext u
      apply ContinuousLinearMap.ext
      intro z
      exact map_smul (show X →L[ℂ] Y from f u) (inner ℂ (x i) z) (x i)
    rw [he]
    exact a.normal_of_inner (duality X Y) (fun u => f u (x i)) k (h i)

/-- Version for a family of bounded operators on unbundled Hilbert spaces. -/
theorem normal_of_dense_family {V U : Type v}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    (a : Duality A) (f : A → V →L[ℂ] U)
    (hadd : ∀ u v, f (u + v) = f u + f v)
    (hsmul : ∀ (c : ℂ) u, f (c • u) = c • f u)
    (hb : ∀ u, ‖f u‖ ≤ ‖u‖)
    (x : I → V) (hd : (Submodule.span ℂ (Set.range x)).topologicalClosure = ⊤)
    (h : ∀ i (y : U), Continuous fun φ => inner ℂ y (f (a.weak.symm φ) (x i))) :
    a.Normal (duality (HilbertCat.of ℂ V) (HilbertCat.of ℂ U)) f := by
  let m : A →ₗ[ℂ] (HilbertCat.of ℂ V ⟶ HilbertCat.of ℂ U) := {
    toFun := f
    map_add' := hadd
    map_smul' := hsmul }
  exact normal_of_dense_vectors a m (M := 1)
    (fun u => (hb u).trans_eq (one_mul _).symm) x hd h

end WStar.Hilbert
