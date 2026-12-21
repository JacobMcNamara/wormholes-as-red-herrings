module
public import Wormholes.TracePairingData
public import Wormholes.KernelExtension

/-!
# Composition in 𝒞_BU^HS, equation (7.1)

Composition on 𝒞_BU^pre is bilinear on finite sums of bordisms.
Proposition B.1 bounds its norm by the product of the two Hilbert
norms. Thus it descends through the quotient by null states and has
a unique jointly continuous extension, as in Corollary B.2.
Associativity follows by density.
-/
@[expose] public noncomputable section
namespace Wormholes

/-- Induction on the completed span of a family of preparation vectors. -/
theorem PositiveKernel.induction_ket {I : Type*} (K : PositiveKernel I)
    {p : K.Hilbert → Prop}
    (hclosed : IsClosed {x | p x}) (hzero : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (a : ℂ) x, p x → p (a • x))
    (hket : ∀ i, p (K.ket i)) (x : K.Hilbert) : p x := by
  have H : (Submodule.span ℂ (Set.range K.ket) : Set K.Hilbert) ⊆ {x | p x} := by
    intro y hy
    change p y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hket i
    | zero => exact hzero
    | add x y _ _ hx hy => exact hadd x y hx hy
    | smul a x _ hx => exact hsmul a x hx
  exact closure_minimal H hclosed (K.dense_span_ket x)

namespace TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C E : Obj}

/-- The two preparations and their overlaps from Figure 18
for each composable pair A ⟶ B ⟶ C. -/
abbrev TraceFolds (bordisms : TracePairingData reflection) := ∀ A B C, bordisms.TraceFold A B C

variable (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

local notation "∣" N "⟩" => bordisms.ket partitionFunction N

theorem exists_composition (A B C : Obj) (p : bordisms.TraceFold A B C) :
    ∃ T : bordisms.HSHom partitionFunction B C →L[ℂ] bordisms.HSHom partitionFunction A B →L[ℂ] bordisms.HSHom
      partitionFunction A C,
      (∀ g f, T ∣g⟩ ∣f⟩ = ∣bordisms.comp g f⟩) ∧ ‖T‖ ≤ 1 :=
  PositiveKernel.exists_bilinear_extension (bordisms.homKernel partitionFunction B C)
    (bordisms.homKernel partitionFunction A B)
    (fun g f => ∣bordisms.comp g f⟩) (bordisms.trace_bound partitionFunction p)

/-- Composition after quotienting null morphisms and completing. -/
def compose (A B C : Obj) : bordisms.HSHom partitionFunction B C →L[ℂ] bordisms.HSHom partitionFunction A
    B →L[ℂ] bordisms.HSHom partitionFunction A C :=
  (exists_composition partitionFunction A B C (traceFolds A B C)).choose

@[simp] theorem compose_ket (g : bordisms.Hom B C) (f : bordisms.Hom A B) :
    compose partitionFunction traceFolds A B C ∣g⟩ ∣f⟩ = ∣bordisms.comp g f⟩ :=
  (exists_composition partitionFunction A B C (traceFolds A B C)).choose_spec.1 g f

theorem compose_unique (T : bordisms.HSHom partitionFunction B C →L[ℂ] bordisms.HSHom partitionFunction A
    B →L[ℂ] bordisms.HSHom partitionFunction A C)
    (h : ∀ g f, T ∣g⟩ ∣f⟩ = ∣bordisms.comp g f⟩) :
    T = compose partitionFunction traceFolds A B C := by
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction B C).dense_span_ket
  rintro _ ⟨g, rfl⟩
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction A B).dense_span_ket
  rintro _ ⟨f, rfl⟩
  exact (h g f).trans (compose_ket partitionFunction traceFolds g f).symm

theorem compose_norm_le (A B C : Obj) : ‖compose partitionFunction traceFolds A B C‖ ≤ 1 :=
  (exists_composition partitionFunction A B C (traceFolds A B C)).choose_spec.2

theorem left_norm_le (A : Obj) (g : bordisms.HSHom partitionFunction B C) :
    ‖compose partitionFunction traceFolds A B C g‖ ≤ ‖g‖ := by
  exact ((compose partitionFunction traceFolds A B C).le_opNorm g).trans
    (by
      simpa using mul_le_mul_of_nonneg_right
        (compose_norm_le partitionFunction traceFolds A B C) (norm_nonneg g))

theorem compose_bound (g : bordisms.HSHom partitionFunction B C) (f : bordisms.HSHom partitionFunction A B) :
    ‖compose partitionFunction traceFolds A B C g f‖ ≤ ‖g‖ * ‖f‖ :=
  ((compose partitionFunction traceFolds A B C g).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (left_norm_le partitionFunction traceFolds A g) (norm_nonneg f))

theorem right_norm_le (C : Obj) (f : bordisms.HSHom partitionFunction A B) :
    ‖(compose partitionFunction traceFolds A B C).flip f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro g
  rw [mul_comm]
  exact compose_bound partitionFunction traceFolds g f

/-- Associativity follows from associativity for bordisms by three applications
of density. -/
theorem compose_assoc (h : bordisms.HSHom partitionFunction C E) (g : bordisms.HSHom partitionFunction B C)
    (f : bordisms.HSHom partitionFunction A B) :
    compose partitionFunction traceFolds A B E (compose partitionFunction traceFolds B C E h g) f =
      compose partitionFunction traceFolds A C E h (compose partitionFunction traceFolds A B C g f) := by
  induction h using (bordisms.homKernel partitionFunction C E).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, smul_apply, hx]
  | hket h =>
    induction g using (bordisms.homKernel partitionFunction B C).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul a x hx => simp only [map_smul, smul_apply, hx]
    | hket g =>
      induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x y hx hy => simp only [map_add, hx, hy]
      | hsmul a x hx => simp only [map_smul, hx]
      | hket f =>
        change compose partitionFunction traceFolds A B E (compose partitionFunction traceFolds B C E ∣h⟩
          ∣g⟩) ∣f⟩ =
          compose partitionFunction traceFolds A C E ∣h⟩ (compose partitionFunction traceFolds A B C ∣g⟩ ∣f⟩)
        rw [compose_ket, compose_ket, compose_ket, compose_ket, bordisms.assoc]

end TracePairingData
end Wormholes
