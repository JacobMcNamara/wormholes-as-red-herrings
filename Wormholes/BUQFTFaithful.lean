module

public import Wormholes.BUQFTIsometry
public import Wormholes.BUWStarExtension
public import WStar.ExtensionFaithful

/-!
# Faithfulness of the extension to 𝒞_BU

For a Hilbert–Schmidt morphism the norm of its image in the target
W*-category equals its operator norm in 𝒞_BU^vN. Extend this equality
from linear combinations of bordisms by continuity. Injectivity on
Hilbert–Schmidt morphisms gives faithfulness on 𝒞_BU^vN and hence,
by considering matrix entries, on 𝒞_BU.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.HomNorm

namespace Wormholes.TracePairingData.BordismDaggerFunctor

universe w

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [MonoidalCategory C] {𝒵 : BordismDaggerFunctor bordisms C}
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (T : 𝒵.TensorProductData boundaryOps partitionFunction) (gluing : boundaryOps.Gluing) {targetStructure :
    WStar.Presentation C}
  (n : 𝒵.Nondegenerate targetStructure cylinders) {A B : Obj}

open scoped CBUvN CBU

namespace TensorProductData

variable (Dg : bordisms.TraceFolds)

theorem norm_hsMap (x : bordisms.HSHom partitionFunction A B) :
    ‖hsMap (T.bounded gluing Dg).hsNormBound A B x‖ = ‖vNOfHS partitionFunction Dg x‖ := by
  refine (dense_embed A B).induction_on x
    (isClosed_eq (hsMap (T.bounded gluing Dg).hsNormBound A B).continuous.norm
      (continuous_regular_norm partitionFunction Dg A B)) ?_
  intro c
  rw [hsMap_embed, T.norm_linearExtension gluing Dg]

theorem hsMap_injective (A B : Obj) :
    Function.Injective (hsMap (T.bounded gluing Dg).hsNormBound A B) := by
  intro x y h
  have he := T.norm_hsMap gluing Dg (x - y)
  rw [map_sub, h, sub_self, norm_zero] at he
  have hz := norm_eq_zero.mp he.symm
  apply sub_eq_zero.mp
  apply regularL_injective partitionFunction Dg cylinders
  change (vNOfHS partitionFunction Dg (x - y)).val = _
  rw [hz]
  funext X
  exact (map_zero (compose partitionFunction Dg X A B)).symm

theorem vNExtension_faithful : (vNExtension (T.bounded gluing Dg) n).Faithful where
  map_injective {X Y f g} he := by
    change lift (T.bounded gluing Dg) n f = lift (T.bounded gluing Dg) n g at he
    apply Subtype.ext
    funext V
    apply ContinuousLinearMap.ext
    intro x
    apply T.hsMap_injective gluing Dg V Y.obj
    rw [← lift_action (T.bounded gluing Dg) n, ← lift_action (T.bounded gluing Dg) n, he]

end TensorProductData

include T gluing n

/-- Every completion of a nondegenerate tensorial realization is faithful. -/
theorem WStarExtension.faithful {Dg : bordisms.TraceFolds} (E : WStarExtension.{w} 𝒵 partitionFunction Dg
    targetStructure) :
    E.functor.Faithful := by
  let := T.vNExtension_faithful gluing n Dg
  exact (E.toExtension (T.bounded gluing Dg) n).faithful CBU.embedding_generates

theorem WStarExtension.norm_map {Dg : bordisms.TraceFolds} (E : WStarExtension.{w} 𝒵 partitionFunction Dg
    targetStructure)
    {X Y : CBU.{w} bordisms partitionFunction Dg} (f : X ⟶ Y) : ‖E.functor.map f‖ = ‖f‖ := by
  let := E.faithful T gluing n
  exact E.functor.norm_map f

end Wormholes.TracePairingData.BordismDaggerFunctor
