module

public import Wormholes.VonNeumannCategory
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# The complex linear dagger structure of the double commutant

The existing category of uniformly bounded regular double-commutant
families is preadditive and complex linear, using exactly the additive
and scalar operations inherited from its hom submodules. Its dagger is
the objectwise Hilbert-space adjoint. No norm or W*-structure on the
bundled hom spaces is asserted here.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- The hom groups are the existing additive groups of the double-commutant
submodules; categorical composition distributes over their addition. -/
instance vNPreadditive : Preadditive (CBUvN bordisms partitionFunction traceFolds) where
  homGroup X Y := inferInstanceAs (AddCommGroup (vNHom partitionFunction traceFolds X.obj Y.obj))
  add_comp X Y V f f' g := by
    apply Subtype.ext
    funext A
    ext x
    change g.val A (f.val A x + f'.val A x) = g.val A (f.val A x) + g.val A (f'.val A x)
    exact map_add (g.val A) _ _
  comp_add X Y V f g g' := by
    apply Subtype.ext
    funext A
    ext x
    rfl

/-- Complex linearity uses the scalar action already carried by each
hom submodule, with no separately transported module structure. -/
instance vNLinear : Linear ℂ (CBUvN bordisms partitionFunction traceFolds) where
  homModule X Y := inferInstanceAs (Module ℂ (vNHom partitionFunction traceFolds X.obj Y.obj))
  smul_comp X Y V c f g := by
    apply Subtype.ext
    funext A
    ext x
    change g.val A (c • f.val A x) = c • g.val A (f.val A x)
    exact map_smul (g.val A) _ _
  comp_smul X Y V f c g := by
    apply Subtype.ext
    funext A
    ext x
    rfl

/-- The dagger of a double-commutant arrow is its objectwise adjoint. -/
def vNDagger {X Y : CBUvN bordisms partitionFunction traceFolds} (f : X ⟶ Y) : Y ⟶ X :=
  ⟨leftFamilyAdjoint partitionFunction f.val, inBicommutant_adjoint partitionFunction traceFolds f.property⟩

@[simp]
theorem vNDagger_apply {X Y : CBUvN bordisms partitionFunction traceFolds} (f : X ⟶ Y) (A : Obj) :
    (vNDagger partitionFunction traceFolds f).val A = (f.val A).adjoint := rfl

@[simp]
theorem vNDagger_invol {X Y : CBUvN bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    vNDagger partitionFunction traceFolds (vNDagger partitionFunction traceFolds f) = f := by
  apply Subtype.ext
  funext A
  exact ContinuousLinearMap.adjoint_adjoint (f.val A)

@[simp]
theorem vNDagger_id (X : CBUvN bordisms partitionFunction traceFolds) :
    vNDagger partitionFunction traceFolds (𝟙 X) = 𝟙 X := by
  apply Subtype.ext
  funext A
  exact ContinuousLinearMap.adjoint_id

@[simp]
theorem vNDagger_comp {X Y V : CBUvN bordisms partitionFunction traceFolds} (f : X ⟶ Y) (g : Y ⟶ V) :
    vNDagger partitionFunction traceFolds (f ≫ g) = vNDagger partitionFunction traceFolds g ≫
      vNDagger partitionFunction traceFolds f := by
  apply Subtype.ext
  funext A
  exact ContinuousLinearMap.adjoint_comp (g.val A) (f.val A)

@[simp]
theorem vNDagger_zero (X Y : CBUvN bordisms partitionFunction traceFolds) :
    vNDagger partitionFunction traceFolds (0 : X ⟶ Y) = 0 := by
  apply Subtype.ext
  funext A
  exact map_zero ContinuousLinearMap.adjoint

@[simp]
theorem vNDagger_add {X Y : CBUvN bordisms partitionFunction traceFolds} (f g : X ⟶ Y) :
    vNDagger partitionFunction traceFolds (f + g) = vNDagger partitionFunction traceFolds f +
      vNDagger partitionFunction traceFolds g := by
  apply Subtype.ext
  funext A
  exact map_add ContinuousLinearMap.adjoint (f.val A) (g.val A)

@[simp]
theorem vNDagger_smul {X Y : CBUvN bordisms partitionFunction traceFolds} (c : ℂ) (f : X ⟶ Y) :
    vNDagger partitionFunction traceFolds (c • f) = star c • vNDagger partitionFunction traceFolds f := by
  apply Subtype.ext
  funext A
  exact ContinuousLinearMap.adjoint.map_smulₛₗ c (f.val A)

/-- The dagger as a conjugate-linear equivalence of the two hom spaces. -/
def vNDaggerEquiv (X Y : CBUvN bordisms partitionFunction traceFolds) : (X ⟶ Y) ≃ₗ⋆[ℂ] (Y ⟶ X) where
  toFun := vNDagger partitionFunction traceFolds
  invFun := vNDagger partitionFunction traceFolds
  left_inv := vNDagger_invol partitionFunction traceFolds
  right_inv := vNDagger_invol partitionFunction traceFolds
  map_add' := vNDagger_add partitionFunction traceFolds
  map_smul' := vNDagger_smul partitionFunction traceFolds

end Wormholes.TracePairingData
