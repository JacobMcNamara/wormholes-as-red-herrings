module

public import Wormholes.BUVonNeumannExtension
public import Wormholes.BUDoubleCoefficient
public import WStar.FullEmbedding
public import WStar.NormalHilbert

/-!
# Normality of the multiplier extension

Precomposing with an approximate identity tests normality in the
target. Each such composite factors through evaluation of the
regular multiplier on a fixed ket. All its Hilbert coefficients
are evaluations on the actual predual, even when the boundary
is viewed in a larger universe of sums.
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
universe w
set_option maxHeartbeats 600000

/-- Normality on the full subcategory of original objects in the
completed category of any given sum universe. -/
theorem normal_on_embedding (X Y : CBUvN bordisms partitionFunction traceFolds) :
    (CBU.presentation.hom (CBU.embedding.{w}.obj X) (CBU.embedding.{w}.obj Y)).Normal
      (targetStructure.hom (𝒵.obj X.obj) (𝒵.obj Y.obj))
        (fun g => (vNExtension h n).map (CBU.embedding.{w}.preimage (X := X) (Y := Y) g)) := by
  let a := CBU.presentation.hom (CBU.embedding.{w}.obj X) (CBU.embedding.{w}.obj Y)
  let f := (liftLinear h n X.obj Y.obj).comp (WStar.preimageLinear CBU.embedding.{w} X Y)
  obtain ⟨M,_,hm⟩ := lift_bound h n X.obj Y.obj
  have hf (g : CBU.embedding.{w}.obj X ⟶ CBU.embedding.{w}.obj Y) : ‖f g‖ ≤ M * ‖g‖ := by
    have e := CBU.embedding_norm.{w} (CBU.embedding.{w}.preimage g)
    rw [Functor.map_preimage] at e
    exact (hm (CBU.embedding.{w}.preimage g)).trans_eq (congrArg (M * ·) e.symm)
  apply targetStructure.normal_of_approx a (n X.obj) f hf
  intro t
  let x := bordisms.ket partitionFunction (cylinders.cyl X.obj t)
  let g (k : CBU.embedding.{w}.obj X ⟶ CBU.embedding.{w}.obj Y) :=
    (CBU.embedding.{w}.preimage (X := X) (Y := Y) k).val X.obj x
  have he : (fun k => 𝒵.map (cylinders.cyl X.obj t) ≫ f k) =
      (fun k => hilbertSchmidtMap X.obj Y.obj (g k)) :=
    funext fun k => lift_map h n (CBU.embedding.{w}.preimage k) (cylinders.cyl X.obj t)
  rw [he]
  exact a.normal_of_inner _ g _ (CBU.continuous_preimage_coeff.{w} X Y X.obj x)

end Wormholes.TracePairingData.BordismDaggerFunctor
