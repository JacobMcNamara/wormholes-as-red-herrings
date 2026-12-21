module

public import Wormholes.FormalConjugateComparison
public import Wormholes.QFTSymmetryComparison
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The full symmetry group is preserved with its strong topology
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection} (𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction)
    {X Y D : FormalBoundary Obj}

variable (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) (partition boundaryGeometry partitionFunction))

def restrictAut : 𝒵₁.Aut ≃* (restrict conjugation₂ 𝒵₁).Aut where
  toEquiv := 𝒵₁.autIso.trans ((restrictIsoEquiv conjugation₂ 𝒵₁ 𝒵₁).trans (restrict conjugation₂ 𝒵₁).autIso.symm)
  map_mul' _ _ := rfl

theorem restrictAut_apply (g : 𝒵₁.Aut) (A : Obj) (x : 𝒵₁.evolution.stateSpace (direct A)) :
    (restrict conjugation₂ 𝒵₁).action A (restrictAut conjugation₂ 𝒵₁ g) x = 𝒵₁.action (direct A) g x := rfl

theorem extendAut_apply (g : (restrict conjugation₂ 𝒵₁).Aut) (X : FormalBoundary Obj)
    (x : 𝒵₁.evolution.stateSpace X) :
    𝒵₁.action X ((restrictAut conjugation₂ 𝒵₁).symm g) x =
      (𝒵₁.map (forget conjugation₂ X)).symm ((restrict conjugation₂ 𝒵₁).action (underlying bordisms X) g
        (𝒵₁.map (forget conjugation₂ X) x)) :=
  rfl

theorem continuous_restrictAut : Continuous (restrictAut conjugation₂ 𝒵₁) := by
  apply (restrict conjugation₂ 𝒵₁).continuous_toAut
  · intro A x
    exact 𝒵₁.continuous_action_apply (direct A) x
  · intro A x
    exact 𝒵₁.continuous_action_inv (direct A) x

theorem continuous_extendAut : Continuous (restrictAut conjugation₂ 𝒵₁).symm := by
  apply 𝒵₁.continuous_toAut
  · intro X x
    exact (𝒵₁.map (forget conjugation₂ X)).symm.continuous.comp
      ((restrict conjugation₂ 𝒵₁).continuous_action_apply (underlying bordisms X)
        (𝒵₁.map (forget conjugation₂ X) x))
  · intro X x
    simp only [← map_inv]
    exact (𝒵₁.map (forget conjugation₂ X)).symm.continuous.comp
      ((restrict conjugation₂ 𝒵₁).continuous_action_inv (underlying bordisms X)
        (𝒵₁.map (forget conjugation₂ X) x))

/-- Both directions are continuous for evaluation of unitaries and their inverses. -/
def autEquiv : 𝒵₁.Aut ≃ₜ* (restrict conjugation₂ 𝒵₁).Aut where
  toMulEquiv := restrictAut conjugation₂ 𝒵₁
  continuous_toFun := continuous_restrictAut conjugation₂ 𝒵₁
  continuous_invFun := continuous_extendAut conjugation₂ 𝒵₁

theorem compact : CompactSpace 𝒵₁.Aut := by
  let _ := (conjugation₂.invariance (restrict conjugation₂ 𝒵₁)).1
  exact (autEquiv conjugation₂ 𝒵₁).symm.toHomeomorph.compactSpace

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
