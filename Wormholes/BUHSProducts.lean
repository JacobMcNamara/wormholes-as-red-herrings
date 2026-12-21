module

public import Wormholes.BUBordismDaggerFunctor
public import Wormholes.MultiplierProduct

/-!
# Dagger products on the Hilbert–Schmidt ideal

The extension to completed kets preserves composition and dagger.
Balancing a double-commutant arrow across such a product is a
consequence of the regular-representation identity.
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

variable (traceFolds) (h : 𝒵.HSNormBound partitionFunction)

local notation "hilbertSchmidtMap" => hsMap h

theorem hsMap_compose (g : bordisms.HSHom partitionFunction B E) (f : bordisms.HSHom partitionFunction A B) :
    hilbertSchmidtMap A E (compose partitionFunction traceFolds A B E g f) = hilbertSchmidtMap A B f ≫ hilbertSchmidtMap B E g := by
  have hg (f : bordisms.Hom A B) :
      (hilbertSchmidtMap A E).comp ((compose partitionFunction traceFolds A B E).flip (bordisms.ket partitionFunction f)) =
        (WStar.HomNorm.precomp (𝒵.map f)).comp (hilbertSchmidtMap B E) := by
    apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction B E).dense_span_ket
    rintro _ ⟨k, rfl⟩
    change hilbertSchmidtMap A E (compose partitionFunction traceFolds A B E (bordisms.ket partitionFunction k)
      (bordisms.ket partitionFunction f)) =
      𝒵.map f ≫ hilbertSchmidtMap B E (bordisms.ket partitionFunction k)
    rw [compose_ket, hsMap_ket, hsMap_ket, 𝒵.comp]
  have hf : (hilbertSchmidtMap A E).comp (compose partitionFunction traceFolds A B E g) =
      (WStar.HomNorm.postcomp (hilbertSchmidtMap B E g)).comp (hilbertSchmidtMap A B) := by
    apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction A B).dense_span_ket
    rintro _ ⟨k, rfl⟩
    change hilbertSchmidtMap A E (compose partitionFunction traceFolds A B E g (bordisms.ket partitionFunction k)) =
      hilbertSchmidtMap A B (bordisms.ket partitionFunction k) ≫ hilbertSchmidtMap B E g
    rw [hsMap_ket]
    exact DFunLike.congr_fun (hg k) g
  exact DFunLike.congr_fun hf f

theorem hsMap_dagger (f : bordisms.HSHom partitionFunction A B) :
    hilbertSchmidtMap B A (bordisms.dagger partitionFunction f) = TauCeti.dagger (hilbertSchmidtMap A B f) := by
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed =>
    exact isClosed_eq ((hilbertSchmidtMap B A).continuous.comp (bordisms.dagger partitionFunction).continuous)
      ((WStar.HomNorm.daggerIso (𝒵.obj A) (𝒵.obj B)).continuous.comp (hilbertSchmidtMap A B).continuous)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, dagger_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, map_smulₛₗ, dagger_smul, ha]; rfl
  | hket f =>
    change hilbertSchmidtMap B A (bordisms.dagger partitionFunction (bordisms.ket partitionFunction f)) = TauCeti.dagger
      (hilbertSchmidtMap A B (bordisms.ket partitionFunction f))
    rw [bordisms.dagger_ket, hsMap_ket, hsMap_ket, 𝒵.adjoint]

theorem hsMap_balance (T : vNHom partitionFunction traceFolds B E)
    (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction V E) :
    hilbertSchmidtMap V B ((T.val V).adjoint g) ≫ TauCeti.dagger (hilbertSchmidtMap A B f) =
      hilbertSchmidtMap V E g ≫ TauCeti.dagger (hilbertSchmidtMap A E (T.val A f)) := by
  have e := congrArg (hilbertSchmidtMap V A) (multiplier_balance partitionFunction traceFolds T.property f g)
  rw [hsMap_compose, hsMap_compose, hsMap_dagger, hsMap_dagger] at e
  exact e

end Wormholes.TracePairingData.BordismDaggerFunctor
