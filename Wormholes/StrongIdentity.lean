module
public import Wormholes.StrongDensity

/-!
# Testing linear identities for a morphism of 𝒞_BU^vN

An equation U(T_X x) = V(T_Y y) for the family (7.23) can be tested
on bordisms. The two evaluations can use different auxiliary spatial
manifolds X and Y in the regular representation (7.15).
-/
@[expose] public noncomputable section
open Filter
open scoped Topology
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B X Y : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)

include cylinders in
theorem strong_identity {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {leftFamily : bordisms.LeftFamily partitionFunction A B} (hT : InBicommutant partitionFunction traceFolds
      leftFamily)
    (U : bordisms.HSHom partitionFunction X B →L[ℂ] W) (V : bordisms.HSHom partitionFunction Y B →L[ℂ] W)
    (x : bordisms.HSHom partitionFunction X A) (y : bordisms.HSHom partitionFunction Y A)
    (h : ∀ f : bordisms.Hom A B, U (left partitionFunction traceFolds X f x) =
      V (left partitionFunction traceFolds Y f y)) :
    U (leftFamily X x) = V (leftFamily Y y) := by
  have hall (a : bordisms.HSHom partitionFunction A B) :
      U (compose partitionFunction traceFolds X A B a x) = V (compose partitionFunction traceFolds Y A B a
        y) := by
    induction a using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
    | hsmul c a ha => simp only [map_smul, smul_apply, ha]
    | hket f => exact h f
  have ht := rightLinear_of_inBicommutant partitionFunction traceFolds hT
  apply tendsto_nhds_unique
    (U.continuous.continuousAt.tendsto.comp (regularL_approx partitionFunction traceFolds cylinders ht X x))
  apply (V.continuous.continuousAt.tendsto.comp (regularL_approx partitionFunction traceFolds cylinders ht
    Y y)).congr'
  exact Eventually.of_forall fun t => (hall (leftFamily A (bordisms.ket partitionFunction (cylinders.cyl A
    t)))).symm

end Wormholes.TracePairingData
