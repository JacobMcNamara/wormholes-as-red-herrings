module

public import Wormholes.BUQFTMoment
public import Wormholes.MultiplierProduct
public import WStar.Squaring

/-!
# The operator norm bound for Proposition C.2

Apply the Hilbert–Schmidt estimate to successive squares 𝒪†𝒪
and use ‖𝒪†𝒪‖₂ ≤ ‖𝒪‖₂ ‖𝒪‖. Iterating gives
‖𝒵(𝒪)‖ ≤ ‖𝒪‖, where the right side is the operator norm
in the regular representation. This proves the boundedness
hypothesis of Lemma C.3, including on null morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {A B : Obj}

section
variable (traceFolds : bordisms.TraceFolds)

theorem vNOfHS_adjoint (x : bordisms.HSHom partitionFunction A B) :
    vNOfHS partitionFunction traceFolds (bordisms.dagger partitionFunction x) =
      vNAdjoint partitionFunction traceFolds (vNOfHS partitionFunction traceFolds x) := by
  apply Subtype.ext
  funext X
  exact (compose_adjoint partitionFunction traceFolds X x).symm

theorem vNOfHS_sq_norm (x : bordisms.HSHom partitionFunction A B) :
    ‖vNOfHS partitionFunction traceFolds (compose partitionFunction traceFolds A B A (bordisms.dagger
      partitionFunction x) x)‖ = ‖vNOfHS partitionFunction traceFolds x‖ ^ 2 := by
  rw [← vN_cstar_identity, ← vNOfHS_adjoint]
  exact congrArg norm (Subtype.ext (regularL_compose partitionFunction traceFolds x (bordisms.dagger
    partitionFunction x)))

theorem hilbert_sq_norm_le (x : bordisms.HSHom partitionFunction A B) :
    ‖compose partitionFunction traceFolds A B A (bordisms.dagger partitionFunction x) x‖ ≤
      ‖x‖ * ‖vNOfHS partitionFunction traceFolds x‖ := by
  have h := ((vNOfHS partitionFunction traceFolds (bordisms.dagger partitionFunction x)).val A).le_opNorm x
  refine h.trans ((mul_le_mul_of_nonneg_right
    (vN_norm_apply_le partitionFunction traceFolds _ A) (norm_nonneg x)).trans_eq ?_)
  rw [vNOfHS_adjoint, vNAdjoint_norm, mul_comm]

end

namespace BordismDaggerFunctor.TensorProductData

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [MonoidalCategory C] {𝒵 : BordismDaggerFunctor bordisms C}
  (T : 𝒵.TensorProductData boundaryOps partitionFunction) (gluing : boundaryOps.Gluing)
variable [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

open scoped WStar.HomNorm

variable (traceFolds : bordisms.TraceFolds)
include T gluing

theorem endo_le_regular (x : bordisms.Hom A A →₀ ℂ) :
    ‖𝒵.linearExtension A A x‖ ≤ ‖vNOfHS partitionFunction traceFolds ((bordisms.homKernel partitionFunction
      A A).embed x)‖ := by
  refine WStar.le_of_iterated_squaring
    (fun f => ‖vNOfHS partitionFunction traceFolds ((bordisms.homKernel partitionFunction A A).embed f)‖)
    (fun f => ‖𝒵.linearExtension A A f‖) (fun f => ‖(bordisms.homKernel partitionFunction A A).embed f‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (T.endo_le_hilbert gluing) ?_ x
  intro f
  refine ⟨bordisms.formalComp (bordisms.formalAdjoint f) f, ?_, ?_, ?_⟩
  · rw [embed_formalComp partitionFunction traceFolds, embed_formalAdjoint, vNOfHS_sq_norm]
  · rw [𝒵.linearExtension_comp, 𝒵.linearExtension_adjoint, CStarCategory.norm_self_comp_dagger]
  · rw [embed_formalComp partitionFunction traceFolds, embed_formalAdjoint]
    exact hilbert_sq_norm_le traceFolds _

/-- Contractivity for all finite sums, including sums in the null ideal. -/
theorem norm_linearExtension_le (x : bordisms.Hom A B →₀ ℂ) :
    ‖𝒵.linearExtension A B x‖ ≤ ‖vNOfHS partitionFunction traceFolds ((bordisms.homKernel partitionFunction
      A B).embed x)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := T.endo_le_regular gluing traceFolds (bordisms.formalComp (bordisms.formalAdjoint x) x)
  rw [𝒵.linearExtension_comp, 𝒵.linearExtension_adjoint, CStarCategory.norm_self_comp_dagger,
    embed_formalComp partitionFunction traceFolds, embed_formalAdjoint, vNOfHS_sq_norm] at h
  exact h

/-- The norm requirement of the multiplier extension follows with constant one. -/
theorem bounded : 𝒵.OperatorNormBound partitionFunction traceFolds := by
  intro A B
  exact ⟨1, zero_le_one, fun x => by rw [one_mul]; exact T.norm_linearExtension_le gluing traceFolds x⟩

end BordismDaggerFunctor.TensorProductData

end Wormholes.TracePairingData
