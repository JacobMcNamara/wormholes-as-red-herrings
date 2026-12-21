module

public import Wormholes.TracePairingData
public import Wormholes.MinimalRealization

/-!
# The identification 𝒞_BU^HS(A → B) ≃ ℋ_{B ⊔ Ā} (§7.1)

The ket bordism |N⟩_Bord of (3.31) prepares a state in the universal
Hilbert space ℋ_{B ⊔ Ā}. Equations (3.32) and (7.6) identify the
two inner products. The ket bordism bijection therefore induces a
unique unitary `ketUnitary` on the completed Hilbert spaces.

For the general lemma on positive kernels it suffices to have a
surjection preserving all overlaps. Different generators can give
the same vector after quotienting by null states.
-/

@[expose] public noncomputable section

namespace Wormholes

namespace PositiveKernel

variable {I J : Type*} (K : PositiveKernel I) (L : PositiveKernel J)

/-- A surjective relabeling preserving all scalar overlaps determines a unique
unitary map between the two completed universal Hilbert spaces. -/
theorem existsUnique_relabelUnitary (f : I → J) (hf : Function.Surjective f)
    (hgram : ∀ i j, K.value i j = L.value (f i) (f j)) :
    ∃! U : K.Hilbert ≃ₗᵢ[ℂ] L.Hilbert, ∀ i, U (K.ket i) = L.ket (f i) := by
  apply existsUnique_minimalRealizationEquiv K.ket (fun i => L.ket (f i))
    K.closure_span_ket
  · have hrange : Set.range (fun i => L.ket (f i)) = Set.range L.ket :=
      hf.range_comp L.ket
    rw [hrange]
    exact L.closure_span_ket
  · intro i j
    rw [K.inner_ket, L.inner_ket]
    exact hgram i j

/-- The canonical unitary induced by a surjective overlap-preserving relabeling. -/
def relabelUnitary (f : I → J) (hf : Function.Surjective f)
    (hgram : ∀ i j, K.value i j = L.value (f i) (f j)) :
    K.Hilbert ≃ₗᵢ[ℂ] L.Hilbert :=
  (K.existsUnique_relabelUnitary L f hf hgram).exists.choose

@[simp]
theorem relabelUnitary_ket (f : I → J) (hf : Function.Surjective f)
    (hgram : ∀ i j, K.value i j = L.value (f i) (f j)) (i : I) :
    K.relabelUnitary L f hf hgram (K.ket i) = L.ket (f i) :=
  (K.existsUnique_relabelUnitary L f hf hgram).exists.choose_spec i

/-- The formula on preparation vectors characterizes the unitary on the completion. -/
theorem relabelUnitary_unique (f : I → J) (hf : Function.Surjective f)
    (hgram : ∀ i j, K.value i j = L.value (f i) (f j))
    (U : K.Hilbert ≃ₗᵢ[ℂ] L.Hilbert)
    (hU : ∀ i, U (K.ket i) = L.ket (f i)) :
    U = K.relabelUnitary L f hf hgram :=
  (K.existsUnique_relabelUnitary L f hf hgram).unique hU
    (K.relabelUnitary_ket L f hf hgram)

end PositiveKernel

namespace TracePairingData

universe u v w r

variable {Closed : Type u} {Obj : Type v}
  [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,w} Closed Obj} (bordisms : TracePairingData.{u,v,w,r} reflection)
  (partitionFunction : PartitionFunction reflection) (A B : Obj)

-- |N⟩_Bord in (3.31), with the subscript distinguishing it from the vector.
local notation "∣" N "⟩ᵦ" => bordisms.ketBordism A B N
local notation "∣" N "⟩" => bordisms.ket partitionFunction N

/-- Equation (3.32) after applying ζ. -/
theorem homKernel_value_ketBordism (f g : bordisms.Hom A B) :
    (bordisms.homKernel partitionFunction A B).value f g =
      (partitionFunction.kernel (bordisms.ketBoundary A B)).value ∣f⟩ᵦ ∣g⟩ᵦ := by
  exact (partitionFunction.kernel (bordisms.ketBoundary A B)).inner_ket ∣f⟩ᵦ ∣g⟩ᵦ

/-- There is a unique unitary 𝒞_BU^HS(A → B) ≅ ℋ_{B ⊔ Ā}
whose value on |N⟩ is the state prepared by |N⟩_Bord. -/
theorem existsUnique_ketUnitary :
    ∃! U : bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] (partitionFunction.kernel (bordisms.ketBoundary A
      B)).Hilbert,
      ∀ f, U ∣f⟩ = (partitionFunction.kernel (bordisms.ketBoundary A B)).ket ∣f⟩ᵦ :=
  (bordisms.homKernel partitionFunction A B).existsUnique_relabelUnitary (partitionFunction.kernel
    (bordisms.ketBoundary A B))
    (bordisms.ketBordism A B) (bordisms.ketBordism A B).surjective (bordisms.homKernel_value_ketBordism
      partitionFunction A B)

/-- Send |N⟩ to the state prepared by |N⟩_Bord, then extend
linearly and continuously. -/
def ketUnitary : bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] (partitionFunction.kernel (bordisms.ketBoundary
    A B)).Hilbert :=
  (bordisms.homKernel partitionFunction A B).relabelUnitary (partitionFunction.kernel (bordisms.ketBoundary A B))
    (bordisms.ketBordism A B) (bordisms.ketBordism A B).surjective (bordisms.homKernel_value_ketBordism
      partitionFunction A B)

@[simp]
theorem ketUnitary_ket (f : bordisms.Hom A B) :
    bordisms.ketUnitary partitionFunction A B ∣f⟩ =
      (partitionFunction.kernel (bordisms.ketBoundary A B)).ket ∣f⟩ᵦ :=
  (bordisms.homKernel partitionFunction A B).relabelUnitary_ket (partitionFunction.kernel
    (bordisms.ketBoundary A B))
    (bordisms.ketBordism A B) (bordisms.ketBordism A B).surjective (bordisms.homKernel_value_ketBordism
      partitionFunction A B) f

@[simp]
theorem ketUnitary_symm_ket (M : reflection.Filling (bordisms.ketBoundary A B)) :
    (bordisms.ketUnitary partitionFunction A B).symm ((partitionFunction.kernel (bordisms.ketBoundary A
      B)).ket M) =
      ∣(bordisms.ketBordism A B).symm M⟩ := by
  apply (bordisms.ketUnitary partitionFunction A B).injective
  simp only [LinearIsometryEquiv.apply_symm_apply, bordisms.ketUnitary_ket,
    Equiv.apply_symm_apply]

/-- The action on the kets determines the unitary. -/
theorem ketUnitary_unique
    (U : bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] (partitionFunction.kernel (bordisms.ketBoundary A
      B)).Hilbert)
    (hU : ∀ f, U ∣f⟩ = (partitionFunction.kernel (bordisms.ketBoundary A B)).ket ∣f⟩ᵦ) :
    U = bordisms.ketUnitary partitionFunction A B :=
  (bordisms.existsUnique_ketUnitary partitionFunction A B).unique hU (bordisms.ketUnitary_ket partitionFunction
    A B)

end TracePairingData

end Wormholes
