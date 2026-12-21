module

public import Wormholes.BUBordismDaggerFunctor
public import Wormholes.BUDoubleCStar
public import Wormholes.LiftFaithful
public import Wormholes.LiftAlgebra
public import WStar.HilbertLimit
import TauCeti.Analysis.CStarAlgebra.Category.Functor

/-!
# Hilbert spaces and Euclidean evolution operators on bordisms

Strong convergence Ĉ_A(β) → 1 in (4.8) implies weak-star (ultraweak)
convergence. This is the non-degeneracy condition for the extension of
the functor. Given the inner product and matrix coefficient identities
for the ket of each N (`HomKetData`), the action of the double commutant
is a faithful linear dagger functor. The C*-category norm comparison
then gives isometry, including on finite linear combinations of bordisms.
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

/-- The dagger functor sending A to its Hilbert space and N to N̂. -/
def hilbertBordismFunctor (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders) :
    BordismDaggerFunctor bordisms (HilbertCat.{0,h} ℂ) where
  obj A := HilbertCat.of ℂ (evolution.stateSpace A)
  map f := evolution.op f
  comp := evolution.comp
  adjoint := evolution.adjoint

theorem hilbertBordismFunctor_nondegenerate (evolution : EuclideanEvolution.{h} spatial partitionFunction
    cylinders) :
    evolution.hilbertBordismFunctor.Nondegenerate WStar.Hilbert.presentation cylinders := by
  intro A
  exact WStar.Hilbert.tendsto_weak_of_strong (evolution.nondegenerate A)

open scoped CBUvN

variable (traceFolds : bordisms.TraceFolds) (K : ∀ A B, evolution.HomKetData.{h,hb,e} A B)

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)

/-- The multiplier representation on the existing QFT state spaces. -/
def qftOnVn : CBUvN bordisms partitionFunction traceFolds ⥤ HilbertCat.{0,h} ℂ where
  obj X := evolution.hilbertBordismFunctor.obj X.obj
  map T := lift K T.property
  map_id X := lift_id traceFolds K X.obj
  map_comp T U := lift_comp K T.property U.property

instance qftOnVn_additive : (qftOnVn traceFolds K).Additive where
  map_add {X Y} {f g} := map_add (liftLinear K traceFolds X.obj Y.obj) f g

instance qftOnVn_linear : (qftOnVn traceFolds K).Linear ℂ where
  map_smul {X Y} f a := map_smul (liftLinear K traceFolds X.obj Y.obj) a f

instance qftOnVn_dagger : (qftOnVn traceFolds K).PreservesDagger where
  map_dagger f := lift_adjoint K f.property

instance qftOnVn_faithful : (qftOnVn traceFolds K).Faithful where
  map_injective {_ _ f g} h := Subtype.ext ((lift_eq_iff K f.property g.property).mp h)

/-- The regular norm is recovered from the action on a single QFT. -/
theorem action_norm_eq_regular (x : bordisms.HSHom partitionFunction A B) :
    ‖(K A B).action x‖ = ‖vNOfHS partitionFunction traceFolds x‖ := by
  rw [← lift_regular traceFolds K x]
  exact (qftOnVn traceFolds K).norm_map (X := d[A]) (Y := d[B]) (vNOfHS partitionFunction traceFolds x)

include K in
theorem norm_hilbertBordismFunctor_linearExtension (x : bordisms.Hom A B →₀ ℂ) :
    ‖evolution.hilbertBordismFunctor.linearExtension A B x‖ = ‖vNOfHS partitionFunction traceFolds
      ((bordisms.homKernel partitionFunction A B).embed x)‖ := by
  rw [← action_norm_eq_regular traceFolds K, HomKetData.action_embed]
  rfl

include K in
theorem hilbertBordismFunctor_bounded : evolution.hilbertBordismFunctor.OperatorNormBound partitionFunction
    traceFolds := by
  intro A B
  exact ⟨1, zero_le_one, fun x => by rw [one_mul, norm_hilbertBordismFunctor_linearExtension traceFolds K]⟩

end Wormholes.TracePairingData.EuclideanEvolution
