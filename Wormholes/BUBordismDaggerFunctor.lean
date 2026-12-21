module

public import Wormholes.VonNeumannNorm
public import WStar.Presentation
public import WStar.HomNorm

/-!
# From bordisms to 𝒞_BU^pre and 𝒞_BU^HS (Appendix C)

Let 𝒟 be a W*-category. A †-functor F on bordisms determines
a complex-linear †-functor on 𝒞_BU^pre by Definition 7.1.
The morphisms here are finite sums ∑ᵢ cᵢ Nᵢ, before quotienting
by null morphisms. Lean records the values on bordisms and forms
the linear extension explicitly.

Lemma C.3 assumes boundedness for the operator norm of the regular
representation. This implies a Hilbert–Schmidt norm bound since
‖𝒪‖ ≤ ‖𝒪‖₂, so the map descends to the quotient and extends by
continuity to 𝒞_BU^HS. For the QFT in Proposition C.2, boundedness
is proved below with constant one.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped Topology WStar.HomNorm

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] {reflection : ReflectionData Closed Obj}

/-- A functor on the non-unital bordism category preserving composition
and †. The tensor product and non-degeneracy enter separately. -/
structure BordismDaggerFunctor (bordisms : TracePairingData reflection) (C : Type*) [Category* C]
    [DaggerCategory C] where
  obj : Obj → C
  map : ∀ {A B}, bordisms.Hom A B → (obj A ⟶ obj B)
  comp : ∀ {A B E} (g : bordisms.Hom B E) (f : bordisms.Hom A B), map (bordisms.comp g f) = map f ≫ map g
  adjoint : ∀ {A B} (f : bordisms.Hom A B), map (bordisms.dag f) = TauCeti.dagger (map f)

namespace BordismDaggerFunctor

variable {bordisms : TracePairingData reflection} {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [∀ X Y : C, Norm (X ⟶ Y)] (𝒵 : BordismDaggerFunctor bordisms C)
  [CommMonoid Closed] [TopologicalSpace Closed] (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)

/-- 𝒵(∑ᵢ cᵢ Nᵢ) = ∑ᵢ cᵢ 𝒵(Nᵢ) on the pre-baby universe category. -/
def linearExtension (A B : Obj) : (bordisms.Hom A B →₀ ℂ) →ₗ[ℂ] (𝒵.obj A ⟶ 𝒵.obj B) :=
  Finsupp.linearCombination ℂ 𝒵.map

/-- The hypothesis of Lemma C.3. For each A, B there is a bound
‖𝒵(𝒪)‖ ≤ M ‖𝒪‖ for the operator norm in the regular representation. -/
def OperatorNormBound : Prop :=
  ∀ A B, ∃ M : ℝ, 0 ≤ M ∧ ∀ c,
    ‖𝒵.linearExtension A B c‖ ≤ M * ‖vNOfHS partitionFunction traceFolds ((bordisms.homKernel partitionFunction
      A B).embed c)‖

/-- The bound with ‖𝒪‖₂ on the right, used to extend to Hilbert–Schmidt morphisms. -/
def HSNormBound : Prop :=
  ∀ A B, ∃ M : ℝ, 0 ≤ M ∧ ∀ c, ‖𝒵.linearExtension A B c‖ ≤ M * ‖(bordisms.homKernel partitionFunction A
    B).embed c‖

/-- Non-degeneracy in Definition C.1. We use the equivalent σ-weak
form of (C.2) allowed in its footnote. `Nondegenerate.strong` proves
σ-strong convergence using the self-adjoint cylinder semigroup. -/
def Nondegenerate (targetStructure : WStar.Presentation C) (cylinders : bordisms.CylinderSemigroup) : Prop :=
  ∀ A, Tendsto (fun t => targetStructure.weak (𝒵.map (cylinders.cyl A t))) (𝓝[>] (0 : ℝ))
    (𝓝 (targetStructure.weak (𝟙 (𝒵.obj A))))

variable {𝒵 partitionFunction traceFolds} {A B : Obj}

theorem OperatorNormBound.hsNormBound (h : 𝒵.OperatorNormBound partitionFunction traceFolds) :
    𝒵.HSNormBound partitionFunction := by
  intro A B
  obtain ⟨M,hM,hm⟩ := h A B
  exact ⟨M, hM, fun c => (hm c).trans
    (mul_le_mul_of_nonneg_left (vNOfHS_norm_le partitionFunction traceFolds _) hM)⟩

theorem dense_embed (A B : Obj) : DenseRange (bordisms.homKernel partitionFunction A B).embed := by
  change Dense (LinearMap.range (bordisms.homKernel partitionFunction A B).embed :
    Set (bordisms.HSHom partitionFunction A B))
  rw [PositiveKernel.range_embed]
  exact (bordisms.homKernel partitionFunction A B).dense_span_ket

variable [DaggerPreadditive C] [DaggerLinear ℂ C] [CStarCategory C]

/-- The continuous extension to 𝒞_BU^HS(A → B) ≅ ℋ_{B ⊔ Ā}. -/
def hsMap (_h : 𝒵.HSNormBound partitionFunction) (A B : Obj) : bordisms.HSHom partitionFunction A B →L[ℂ]
    (𝒵.obj A ⟶ 𝒵.obj B) :=
  (𝒵.linearExtension A B).extendOfNorm (bordisms.homKernel partitionFunction A B).embed

theorem hsMap_embed (h : 𝒵.HSNormBound partitionFunction) (c : bordisms.Hom A B →₀ ℂ) :
    hsMap h A B ((bordisms.homKernel partitionFunction A B).embed c) = 𝒵.linearExtension A B c := by
  obtain ⟨M, _, hm⟩ := h A B
  exact LinearMap.extendOfNorm_eq (dense_embed A B) ⟨M, hm⟩ c

@[simp] theorem hsMap_ket (h : 𝒵.HSNormBound partitionFunction) (f : bordisms.Hom A B) :
    hsMap h A B (bordisms.ket partitionFunction f) = 𝒵.map f := by
  simpa [linearExtension, PositiveKernel.embed_single] using hsMap_embed h (Finsupp.single f 1)

/-- Norm continuity for the regular representation in the uniform multiplier norm. -/
theorem continuous_regular_norm (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) (A B : Obj) :
    Continuous (fun x : bordisms.HSHom partitionFunction A B => ‖vNOfHS partitionFunction traceFolds x‖) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have e : vNOfHS partitionFunction traceFolds x - vNOfHS partitionFunction traceFolds y =
    vNOfHS partitionFunction traceFolds (x - y) := by
    apply Subtype.ext
    funext V
    exact (map_sub (compose partitionFunction traceFolds V A B) x y).symm
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact (abs_norm_sub_norm_le _ _).trans (e ▸ vNOfHS_norm_le partitionFunction traceFolds (x - y))

theorem hsMap_bound (h : 𝒵.OperatorNormBound partitionFunction traceFolds) (A B : Obj) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : bordisms.HSHom partitionFunction A B,
      ‖hsMap h.hsNormBound A B x‖ ≤ M * ‖vNOfHS partitionFunction traceFolds x‖ := by
  obtain ⟨M,hM,hm⟩ := h A B
  refine ⟨M,hM,fun x => ?_⟩
  refine (dense_embed A B).induction_on x
    (isClosed_le (hsMap h.hsNormBound A B).continuous.norm
      (continuous_const.mul (continuous_regular_norm partitionFunction traceFolds A B))) ?_
  intro c
  rw [hsMap_embed]
  exact hm c

end BordismDaggerFunctor
end Wormholes.TracePairingData
