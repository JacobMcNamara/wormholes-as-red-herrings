module

public import Wormholes.BUQFTBordismFunctor
public import Wormholes.BUVonNeumannUniversalProperty

/-!
# The Hilbert multiplier representation is the normal extension

The identity on the original QFT intertwines the previously constructed
action of the double commutant and the abstract extension. In particular
the former is normal and the latter is faithful.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h hb e

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {A B : Obj}

open scoped CBUvN

variable (traceFolds : bordisms.TraceFolds) (K : ∀ A B, evolution.HomKetData.{h,hb,e} A B)

local notation "vNExtension" => BordismDaggerFunctor.vNExtension (hilbertBordismFunctor_bounded traceFolds K)
  evolution.hilbertBordismFunctor_nondegenerate

theorem vNExtension_map_qftOnVn {X Y : CBUvN bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    (vNExtension).map f = (qftOnVn traceFolds K).map f := by
  refine (Category.comp_id _).symm.trans ((BordismDaggerFunctor.natural_vNExtension
    (hilbertBordismFunctor_bounded traceFolds K) evolution.hilbertBordismFunctor_nondegenerate
      (qftOnVn traceFolds K)
    (fun A => 𝟙 (evolution.hilbertBordismFunctor.obj A)) ?_ X Y f).trans (Category.id_comp _))
  intro A B g
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (lift_bordism traceFolds K g).symm

theorem qftOnVn_normal :
    CBU.vNPresentation.Normal WStar.Hilbert.presentation (qftOnVn traceFolds K) := by
  intro X Y
  have e : (vNExtension).map (X := X) (Y := Y) = (qftOnVn traceFolds K).map :=
    funext (vNExtension_map_qftOnVn traceFolds K)
  have h := BordismDaggerFunctor.normal_vNExtension (hilbertBordismFunctor_bounded traceFolds K)
    evolution.hilbertBordismFunctor_nondegenerate X Y
  rw [e] at h
  exact h

theorem hilbertVnExtension_faithful : (vNExtension).Faithful where
  map_injective {X Y f g} he := by
    rw [vNExtension_map_qftOnVn, vNExtension_map_qftOnVn] at he
    exact (qftOnVn traceFolds K).map_injective he

end Wormholes.TracePairingData.EuclideanEvolution
