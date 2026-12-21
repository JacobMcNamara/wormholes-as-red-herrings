module

public import Wormholes.BUBordismDaggerFunctor

/-!
# Products and adjoints of finite superpositions

The free linearization keeps coefficients before the null quotient.
Products and adjoints have the same formulas both on its Hilbert
quotient and in an arbitrary linear dagger representation.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] {reflection : ReflectionData Closed Obj}
  (bordisms : TracePairingData reflection) {A B E : Obj}

/-- Bilinear extension of composition of bordisms. -/
def formalComp : (bordisms.Hom B E →₀ ℂ) →ₗ[ℂ] (bordisms.Hom A B →₀ ℂ) →ₗ[ℂ] (bordisms.Hom A E →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun g => Finsupp.lmapDomain ℂ ℂ (bordisms.comp g)

/-- Conjugate the coefficients and reverse every bordism. -/
def formalAdjoint : (bordisms.Hom A B →₀ ℂ) →ₗ⋆[ℂ] (bordisms.Hom B A →₀ ℂ) :=
  (Finsupp.lmapDomain ℂ ℂ bordisms.dag).comp
    (Finsupp.mapRange.linearMap (starLinearEquiv ℂ (A := ℂ)).toLinearMap)

variable {bordisms}

@[simp] theorem formalComp_single (g : bordisms.Hom B E) (f : bordisms.Hom A B) (a b : ℂ) :
    bordisms.formalComp (Finsupp.single g a) (Finsupp.single f b) =
      Finsupp.single (bordisms.comp g f) (a * b) := by
  simp [formalComp, Finsupp.smul_single]

@[simp] theorem formalAdjoint_single (f : bordisms.Hom A B) (a : ℂ) :
    bordisms.formalAdjoint (Finsupp.single f a) = Finsupp.single (bordisms.dag f) (star a) := by
  simp [formalAdjoint]

section Representation

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  (𝒵 : BordismDaggerFunctor bordisms C)

theorem BordismDaggerFunctor.linearExtension_comp (g : bordisms.Hom B E →₀ ℂ) (f : bordisms.Hom A B →₀ ℂ) :
    𝒵.linearExtension A E (bordisms.formalComp g f) = 𝒵.linearExtension A B f ≫ 𝒵.linearExtension B E g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g h hg hh => simp only [map_add, LinearMap.add_apply, Preadditive.comp_add, hg, hh]
  | single g a =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f h hf hh => simp only [map_add, Preadditive.add_comp, hf, hh]
    | single f b =>
      simp only [formalComp_single, BordismDaggerFunctor.linearExtension, Finsupp.linearCombination_single,
        𝒵.comp, Linear.smul_comp, Linear.comp_smul, smul_smul]

variable [DaggerPreadditive C] [DaggerLinear ℂ C]

theorem BordismDaggerFunctor.linearExtension_adjoint (f : bordisms.Hom A B →₀ ℂ) :
    𝒵.linearExtension B A (bordisms.formalAdjoint f) = TauCeti.dagger (𝒵.linearExtension A B f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, dagger_add, hf, hg]
  | single f a =>
    simp only [formalAdjoint_single, BordismDaggerFunctor.linearExtension, Finsupp.linearCombination_single,
      𝒵.adjoint, dagger_smul]

end Representation

variable [CommMonoid Closed] [TopologicalSpace Closed] (partitionFunction : PartitionFunction reflection)

theorem embed_formalComp (traceFolds : bordisms.TraceFolds) (g : bordisms.Hom B E →₀ ℂ)
    (f : bordisms.Hom A B →₀ ℂ) :
    (bordisms.homKernel partitionFunction A E).embed (bordisms.formalComp g f) =
      compose partitionFunction traceFolds A B E ((bordisms.homKernel partitionFunction B E).embed g)
        ((bordisms.homKernel partitionFunction A B).embed f) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g h hg hh => simp only [map_add, LinearMap.add_apply, add_apply, hg, hh]
  | single g a =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f h hf hh => simp only [map_add, hf, hh]
    | single f b =>
      simp only [formalComp_single, PositiveKernel.embed_single, map_smul, smul_apply, smul_smul]
      rw [mul_comm a b]
      exact congrArg ((b * a) • ·) (compose_ket partitionFunction traceFolds g f).symm

theorem embed_formalAdjoint (f : bordisms.Hom A B →₀ ℂ) :
    (bordisms.homKernel partitionFunction B A).embed (bordisms.formalAdjoint f) =
      bordisms.dagger partitionFunction ((bordisms.homKernel partitionFunction A B).embed f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single f a =>
    simp only [formalAdjoint_single, PositiveKernel.embed_single, map_smulₛₗ, starRingEnd_apply]
    exact congrArg (star a • ·) (bordisms.dagger_ket partitionFunction f).symm

end Wormholes.TracePairingData
