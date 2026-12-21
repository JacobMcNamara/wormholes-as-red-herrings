module

public import Wormholes.BUVonNeumannExtensionLimit

/-!
# The linear dagger action on the double commutant

The action on the completed ideal determines products and identities.
The adjoint law follows by testing on both sides and using balance.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Filter
open scoped Topology WStar.HomNorm

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {cylinders :
    bordisms.CylinderSemigroup}
  {𝒵 : BordismDaggerFunctor bordisms C} {A B E V : Obj}

variable {targetStructure : WStar.Presentation C} (h : 𝒵.OperatorNormBound partitionFunction traceFolds)
  (n : 𝒵.Nondegenerate targetStructure cylinders)

local notation "hilbertSchmidtMap" => hsMap h.hsNormBound

theorem lift_regular (x : bordisms.HSHom partitionFunction A B) :
    lift h n (vNOfHS partitionFunction traceFolds x) = hilbertSchmidtMap A B x := by
  symm
  apply lift_unique
  intro i
  change 𝒵.map i ≫ hilbertSchmidtMap A B x = hilbertSchmidtMap A B (compose partitionFunction traceFolds A A B x (bordisms.ket
    partitionFunction i))
  rw [hsMap_compose, hsMap_ket]

@[simp] theorem lift_bordism (f : bordisms.Hom A B) :
    lift h n (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction f)) = 𝒵.map f := by
  rw [lift_regular, hsMap_ket]

theorem lift_id (A : Obj) :
    lift h n (⟨_, inBicommutant_id partitionFunction traceFolds A⟩ : vNHom partitionFunction traceFolds A A) =
      𝟙 (𝒵.obj A) := by
  symm
  apply lift_unique
  intro i
  rw [Category.comp_id]
  exact (hsMap_ket _ i).symm

theorem lift_comp (T : vNHom partitionFunction traceFolds A B) (U : vNHom partitionFunction traceFolds B E) :
    lift h n (vNComp partitionFunction traceFolds T U) = lift h n T ≫ lift h n U := by
  symm
  apply lift_unique
  intro i
  rw [← Category.assoc, lift_map, lift_action]
  rfl

def liftLinear (A B : Obj) : vNHom partitionFunction traceFolds A B →ₗ[ℂ] (𝒵.obj A ⟶ 𝒵.obj B) where
  toFun := lift h n
  map_add' T U := by
    symm
    apply lift_unique
    intro i
    rw [Preadditive.comp_add, lift_map, lift_map, ← map_add]
    rfl
  map_smul' c T := by
    symm
    apply lift_unique
    intro i
    rw [Linear.comp_smul, lift_map, ← map_smul]
    rfl

theorem lift_adjoint (T : vNHom partitionFunction traceFolds A B) :
    lift h n (vNAdjoint partitionFunction traceFolds T) = TauCeti.dagger (lift h n T) := by
  apply ext_on_bordisms n
  intro j
  rw [lift_map]
  apply TauCeti.dagger_inj.mp
  apply ext_on_bordisms n
  intro i
  rw [dagger_comp, dagger_dagger, ← Category.assoc (𝒵.map i), lift_map]
  have he := hsMap_balance traceFolds h.hsNormBound T (bordisms.ket partitionFunction i)
    (bordisms.ket partitionFunction j)
  have e := congrArg TauCeti.dagger he
  rw [dagger_comp, dagger_comp, dagger_dagger, dagger_dagger, hsMap_ket, hsMap_ket] at e
  exact e

end Wormholes.TracePairingData.BordismDaggerFunctor
