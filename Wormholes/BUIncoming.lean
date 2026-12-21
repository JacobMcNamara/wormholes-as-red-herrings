module

public import Wormholes.BUSectorFunctor
public import Wormholes.BUDaggerNormal

/-!
# Incoming multiplicity spaces

For a simple sector μ the Hilbert space Hom(X, μ) is conjugate to Hom(μ, X)
via the categorical dagger. The inner product is the scalar of the composite
`dagger f ≫ g`, and precomposition acts contravariantly by bounded operators.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ X Y V : CBU.{w} bordisms partitionFunction traceFolds} (h : IsSector μ)

/-- The conjugate inner product on the original complete normed hom space. -/
@[instance_reducible] def incomingInner (X : CBU.{w} bordisms partitionFunction traceFolds) :
    InnerProductSpace ℂ (X ⟶ μ) where
  toNormedSpace := homNormedSpace X μ
  inner f g := sectorGram h (dagger g) (dagger f)
  norm_sq_eq_re_inner f := by
    change ‖f‖ ^ 2 = (sectorGram h (dagger f) (dagger f)).re
    rw [sectorGram_self, Complex.ofReal_re, dagger_norm]
  conj_inner_symm f g := (sectorInner h X).conj_inner_symm (dagger g) (dagger f)
  add_left f g k := by
    let := sectorInner h X
    change inner ℂ (dagger k) (dagger (f + g)) =
      inner ℂ (dagger k) (dagger f) + inner ℂ (dagger k) (dagger g)
    rw [dagger_add, inner_add_right]
  smul_left f g c := by
    let := sectorInner h X
    change inner ℂ (dagger g) (dagger (c • f)) = star c * inner ℂ (dagger g) (dagger f)
    rw [dagger_smul, inner_smul_right]

def incoming (X : CBU.{w} bordisms partitionFunction traceFolds) : HilbertObject :=
  @HilbertObject.mk (X ⟶ μ) (homNormedAddCommGroup X μ) (incomingInner h X) (homCompleteSpace X μ)

theorem incoming_inner (f g : (incoming h X).space) :
    inner ℂ f g = sectorGram h (dagger g) (dagger f) := rfl

theorem incoming_spec (f g : (incoming h X).space) :
    dagger f ≫ g = inner ℂ f g • 𝟙 μ := by
  have hs := sectorGram_spec h (dagger g) (dagger f)
  rw [dagger_dagger g] at hs
  exact hs

/-- The categorical dagger identifies the two Hilbert spaces antiunitarily. -/
def multiplicityDagger (X : CBU.{w} bordisms partitionFunction traceFolds) :
    (multiplicity h X).space ≃ₗᵢ⋆[ℂ] (incoming h X).space :=
  daggerIsometry μ X

@[simp] theorem multiplicityDagger_apply (X : CBU.{w} bordisms partitionFunction traceFolds) (f : (multiplicity h X).space) :
    multiplicityDagger h X f = dagger f := rfl

@[simp] theorem multiplicityDagger_symm_apply (X : CBU.{w} bordisms partitionFunction traceFolds) (g : (incoming h X).space) :
    (multiplicityDagger h X).symm g = dagger g := rfl

theorem multiplicityDagger_inner (X : CBU.{w} bordisms partitionFunction traceFolds) (f g :
    (multiplicity h X).space) :
    inner ℂ (multiplicityDagger h X f) (multiplicityDagger h X g) = inner ℂ g f := by
  change sectorGram h (dagger (dagger g)) (dagger (dagger f)) = sectorGram h g f
  rw [dagger_dagger g, dagger_dagger f]

/-- The contravariant action on arrows into a sector. -/
def incomingMap (f : X ⟶ Y) : (incoming h Y).space →L[ℂ] (incoming h X).space :=
  precompCLM (V := μ) f

theorem incomingMap_apply (f : X ⟶ Y) (g : (incoming h Y).space) :
    incomingMap h f g = f ≫ g := rfl

theorem incomingMap_id (X : CBU.{w} bordisms partitionFunction traceFolds) :
    incomingMap h (𝟙 X) = ContinuousLinearMap.id ℂ (incoming h X).space :=
  ContinuousLinearMap.ext fun g => Category.id_comp g

theorem incomingMap_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    incomingMap h (f ≫ g) = (incomingMap h f).comp (incomingMap h g) :=
  ContinuousLinearMap.ext fun k => Category.assoc f g k

theorem incomingMap_norm_le (f : X ⟶ Y) : ‖incomingMap h f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound (precompCLM (V := μ) f) (norm_nonneg _)
    (fun g => (comp_norm_le f g).trans_eq (mul_comm _ _))

theorem incomingMap_dagger (f : X ⟶ Y) :
    incomingMap h (dagger f) = (incomingMap h f).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  apply smul_left_injective ℂ h.1
  change inner ℂ (incomingMap h (dagger f) x) y • 𝟙 μ = inner ℂ x (incomingMap h f y) • 𝟙 μ
  rw [← incoming_spec, ← incoming_spec, incomingMap_apply, incomingMap_apply,
    dagger_comp (dagger f) x, dagger_dagger f, Category.assoc (dagger x) f y]

theorem incomingMap_multiplicityDagger (f : X ⟶ Y) (g : (multiplicity h Y).space) :
    incomingMap h f (multiplicityDagger h Y g) = multiplicityDagger h X (g ≫ dagger f) := by
  change f ≫ dagger g = dagger (g ≫ dagger f)
  rw [dagger_comp g (dagger f), dagger_dagger f]

end Wormholes.TracePairingData.CBU
