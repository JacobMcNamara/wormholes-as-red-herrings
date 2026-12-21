module

public import Wormholes.BUVonNeumannLinearMap
public import Wormholes.BUDoubleDagger

/-!
# The †-functor 𝒞_BU^vN → 𝒟 of (C.6)

The extension sends each manifold B to F(B). It agrees with F
on the image of bordisms under (7.24). Normality is proved separately.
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


def vNExtension : CBUvN bordisms partitionFunction traceFolds ⥤ C where
  obj X := 𝒵.obj X.obj
  map T := lift h n T
  map_id X := lift_id h n X.obj
  map_comp T U := lift_comp h n T U

instance extension_additive : (vNExtension h n).Additive where
  map_add {X Y} {T U} := map_add (liftLinear h n X.obj Y.obj) T U

instance extension_linear : (vNExtension h n).Linear ℂ where
  map_smul {X Y} T c := map_smul (liftLinear h n X.obj Y.obj) c T

instance extension_dagger : (vNExtension h n).PreservesDagger where
  map_dagger T := lift_adjoint h n T

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)

theorem vNExtension_map (f : bordisms.Hom A B) :
    (vNExtension h n).map (X := d[A]) (Y := d[B]) (vNOfHS partitionFunction traceFolds (bordisms.ket
      partitionFunction f)) =
      𝒵.map f :=
  lift_bordism h n f

end Wormholes.TracePairingData.BordismDaggerFunctor
