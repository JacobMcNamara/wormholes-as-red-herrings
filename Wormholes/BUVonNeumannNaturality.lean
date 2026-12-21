module

public import Wormholes.BUVonNeumannExtension
public import Wormholes.BUDoubleCStar

/-!
# Naturality on the generators determines naturality on multipliers

Any family of comparison maps intertwining the original geometric
arrows intertwines the extension on the whole double commutant.
The other functor need not be assumed normal.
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

open scoped CBUvN
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "reg" => vNOfHS partitionFunction traceFolds

variable (targetFunctor : CBUvN bordisms partitionFunction traceFolds ⥤ C) [targetFunctor.Additive] [targetFunctor.Linear ℂ] [targetFunctor.PreservesDagger]
  (u : ∀ A, 𝒵.obj A ⟶ targetFunctor.obj ⟨A⟩)
  (hu : ∀ {A B : Obj} (f : bordisms.Hom A B), 𝒵.map f ≫ u B =
    u A ≫ targetFunctor.map (X := ⟨A⟩) (Y := ⟨B⟩) (vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction f)))

private theorem continuous_regular_map (A B : Obj) :
    Continuous fun x : bordisms.HSHom partitionFunction A B => targetFunctor.map (X := d[A]) (Y := d[B]) (reg x) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have e : (reg x : d[A] ⟶ d[B]) - reg y = reg (x - y) := by
    apply Subtype.ext
    funext V
    exact (map_sub (compose partitionFunction traceFolds V A B) x y).symm
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← targetFunctor.map_sub, e]
  exact (targetFunctor.norm_map_le _).trans (vNOfHS_norm_le partitionFunction traceFolds _)

include hu in
theorem natural_regular (x : bordisms.HSHom partitionFunction A B) :
    hilbertSchmidtMap A B x ≫ u B = u A ≫ targetFunctor.map (X := d[A]) (Y := d[B]) (reg x) := by
  induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed =>
    exact isClosed_eq ((WStar.HomNorm.postcomp (u B)).continuous.comp (hilbertSchmidtMap A B).continuous)
      ((WStar.HomNorm.precomp (u A)).continuous.comp (continuous_regular_map targetFunctor A B))
  | hzero =>
    have e : (reg (0 : bordisms.HSHom partitionFunction A B) : d[A] ⟶ d[B]) = 0 := by
      apply Subtype.ext
      funext V
      exact map_zero (compose partitionFunction traceFolds V A B)
    rw [map_zero, e, targetFunctor.map_zero, Limits.zero_comp, Limits.comp_zero]
  | hadd x y hx hy =>
    have e : (reg (x + y) : d[A] ⟶ d[B]) = reg x + reg y := by
      apply Subtype.ext
      funext V
      exact map_add (compose partitionFunction traceFolds V A B) x y
    rw [map_add, e, targetFunctor.map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hy]
  | hsmul c x hx =>
    have e : (reg (c • x) : d[A] ⟶ d[B]) = c • reg x := by
      apply Subtype.ext
      funext V
      exact map_smul (compose partitionFunction traceFolds V A B) c x
    rw [map_smul, e, targetFunctor.map_smul, Linear.smul_comp, Linear.comp_smul, hx]
  | hket f =>
    change hilbertSchmidtMap A B (bordisms.ket partitionFunction f) ≫ u B = _
    rw [hsMap_ket]
    exact hu f

include hu in
theorem natural_vNExtension (X Y : CBUvN bordisms partitionFunction traceFolds) (T : X ⟶ Y) :
    (vNExtension h n).map T ≫ u Y.obj = u X.obj ≫ targetFunctor.map T := by
  apply targetStructure.ext_of_approx (n X.obj)
  intro t
  let i := cylinders.cyl X.obj t
  have e : (reg (bordisms.ket partitionFunction i) : X ⟶ X) ≫ T = reg (T.val X.obj (bordisms.ket
    partitionFunction i)) := by
    apply Subtype.ext
    exact (multiplier_regularL_family partitionFunction traceFolds T.property (bordisms.ket partitionFunction
      i)).symm
  change 𝒵.map i ≫ lift h n T ≫ u Y.obj = _
  rw [← Category.assoc, lift_map, natural_regular h targetFunctor u hu, ← e, targetFunctor.map_comp,
    ← Category.assoc (𝒵.map i), hu i, Category.assoc]

end Wormholes.TracePairingData.BordismDaggerFunctor
