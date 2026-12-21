module
public import Wormholes.Composition
public import Wormholes.TracePairingDagger
public import Wormholes.UniversalAtEmpty

/-!
# Partial composition on ℋ_{B ⊔ Ā} (§7.2)

With A fixed, `left` acts by partial composition (7.8), the
Ā-twisted representation (7.9). With C fixed, `right C f`
acts by precomposition with f. In the notation of (7.12) the
morphism there is f†, so its adjoint is f.

The two actions commute by associativity and together give the
regular representation (7.15). Equations
(7.6) and (7.10) give the adjoint identities and their extensions
by continuity to Hilbert–Schmidt morphisms.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C E : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

local notation "∣" N "⟩" => bordisms.ket partitionFunction N

/-- |M⟩ ↦ |g ∘ M⟩ with the boundary Ā fixed. -/
def left (A : Obj) (g : bordisms.Hom B C) : bordisms.HSHom partitionFunction A B →L[ℂ] bordisms.HSHom
    partitionFunction A C :=
  compose partitionFunction traceFolds A B C ∣g⟩

/-- |N⟩ ↦ |N ∘ f⟩ with the boundary C fixed. -/
def right (C : Obj) (f : bordisms.Hom A B) : bordisms.HSHom partitionFunction B C →L[ℂ] bordisms.HSHom
    partitionFunction A C :=
  (compose partitionFunction traceFolds A B C).flip ∣f⟩

@[simp] theorem left_ket (g : bordisms.Hom B C) (f : bordisms.Hom A B) :
    left partitionFunction traceFolds A g ∣f⟩ = ∣bordisms.comp g f⟩ := compose_ket partitionFunction traceFolds
      g f

@[simp] theorem right_ket (f : bordisms.Hom A B) (g : bordisms.Hom B C) :
    right partitionFunction traceFolds C f ∣g⟩ = ∣bordisms.comp g f⟩ := compose_ket partitionFunction
      traceFolds g f

theorem left_comp (A : Obj) (h : bordisms.Hom C E) (g : bordisms.Hom B C) :
    left partitionFunction traceFolds A (bordisms.comp h g) = (left partitionFunction traceFolds A h).comp
      (left partitionFunction traceFolds A g) := by
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction A B).dense_span_ket
  rintro _ ⟨f, rfl⟩
  change left partitionFunction traceFolds A (bordisms.comp h g) ∣f⟩ = left partitionFunction traceFolds A h
    (left partitionFunction traceFolds A g ∣f⟩)
  rw [left_ket, left_ket, left_ket, bordisms.assoc]

theorem right_comp (E : Obj) (g : bordisms.Hom B C) (f : bordisms.Hom A B) :
    right partitionFunction traceFolds E (bordisms.comp g f) = (right partitionFunction traceFolds E f).comp
      (right partitionFunction traceFolds E g) := by
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction C E).dense_span_ket
  rintro _ ⟨h, rfl⟩
  change right partitionFunction traceFolds E (bordisms.comp g f) ∣h⟩ = right partitionFunction traceFolds E f
    (right partitionFunction traceFolds E g ∣h⟩)
  rw [right_ket, right_ket, right_ket, bordisms.assoc]

theorem left_right_commute (h : bordisms.Hom C E) (f : bordisms.Hom A B) :
    (left partitionFunction traceFolds A h).comp (right partitionFunction traceFolds C f) =
      (right partitionFunction traceFolds E f).comp (left partitionFunction traceFolds B h) := by
  ext g
  exact (compose_assoc partitionFunction traceFolds ∣h⟩ g ∣f⟩).symm

theorem left_adjoint (A : Obj) (g : bordisms.Hom B C) :
    (left partitionFunction traceFolds A g).adjoint = left partitionFunction traceFolds A (bordisms.dag g) := by
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction A C).dense_span_ket
  rintro _ ⟨h, rfl⟩
  apply (bordisms.homKernel partitionFunction A B).ext_of_inner_ket
  intro f
  change inner ℂ ∣f⟩ ((left partitionFunction traceFolds A g).adjoint ∣h⟩) =
    inner ℂ ∣f⟩ (left partitionFunction traceFolds A (bordisms.dag g) ∣h⟩)
  rw [ContinuousLinearMap.adjoint_inner_right, left_ket, left_ket, bordisms.overlap, bordisms.overlap,
    bordisms.tracePairing_left]

theorem right_adjoint (C : Obj) (f : bordisms.Hom A B) :
    (right partitionFunction traceFolds C f).adjoint = right partitionFunction traceFolds C (bordisms.dag
      f) := by
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction A C).dense_span_ket
  rintro _ ⟨h, rfl⟩
  apply (bordisms.homKernel partitionFunction B C).ext_of_inner_ket
  intro g
  change inner ℂ ∣g⟩ ((right partitionFunction traceFolds C f).adjoint ∣h⟩) =
    inner ℂ ∣g⟩ (right partitionFunction traceFolds C (bordisms.dag f) ∣h⟩)
  rw [ContinuousLinearMap.adjoint_inner_right, right_ket, right_ket, bordisms.overlap, bordisms.overlap,
    bordisms.tracePairing_right]

theorem compose_adjoint (A : Obj) (g : bordisms.HSHom partitionFunction B C) :
    (compose partitionFunction traceFolds A B C g).adjoint = compose partitionFunction traceFolds A C B
      (bordisms.dagger partitionFunction g) := by
  induction g using (bordisms.homKernel partitionFunction B C).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, map_smulₛₗ, hx]
  | hket g =>
    change (left partitionFunction traceFolds A g).adjoint = compose partitionFunction traceFolds A C B
      (bordisms.dagger partitionFunction ∣g⟩)
    rw [bordisms.dagger_ket, left_adjoint]
    rfl

theorem flip_compose_adjoint (C : Obj) (f : bordisms.HSHom partitionFunction A B) :
    ((compose partitionFunction traceFolds A B C).flip f).adjoint =
      (compose partitionFunction traceFolds B A C).flip (bordisms.dagger partitionFunction f) := by
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, map_smulₛₗ, hx]
  | hket f =>
    change (right partitionFunction traceFolds C f).adjoint = (compose partitionFunction traceFolds B A C).flip
      (bordisms.dagger partitionFunction ∣f⟩)
    rw [bordisms.dagger_ket, right_adjoint]
    rfl

end Wormholes.TracePairingData
