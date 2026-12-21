module

public import Wormholes.BUPresentation

/-!
# Normal matrix coefficients on the regular double commutant
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

open scoped CBUvN
universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBUvN bordisms partitionFunction traceFolds}

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 65000

/-- One-term sums retain every matrix coefficient of the original
regular operators, for any universe of formal sums. -/
theorem continuous_preimage_coeff (X Y : CBUvN bordisms partitionFunction traceFolds)
    (V : Obj) (x : bordisms.HSHom partitionFunction V X.obj) (y : bordisms.HSHom partitionFunction V Y.obj) :
    Continuous fun φ : WeakDual ℂ (Predual (embedding.{w}.obj X) (embedding.{w}.obj Y)) =>
      inner ℂ y ((embedding.{w}.preimage (X := X) (Y := Y)
        (fromWeak (X := embedding.{w}.obj X) (Y := embedding.{w}.obj Y) φ)).val V x) := by
  let u : (BUSum.singleton.{w} X).overlapSpace V := lp.single 2 PUnit.unit x
  let v : (BUSum.singleton.{w} Y).overlapSpace V := lp.single 2 PUnit.unit y
  let c := OperatorPredual.matrixCoeff
    (operatorSpace (embedding.{w}.obj X) (embedding.{w}.obj Y)) V u v
  refine (WeakDual.eval_continuous (𝕜 := ℂ) (E := Predual (embedding.{w}.obj X)
    (embedding.{w}.obj Y)) c).congr fun φ => ?_
  let f := embedding.{w}.preimage (X := X) (Y := Y)
    (fromWeak (X := embedding.{w}.obj X) (Y := embedding.{w}.obj Y) φ)
  have he : weak (embedding.{w}.map f) = φ := by
    unfold f
    rw [Functor.map_preimage, weak_fromWeak]
  change φ c = inner ℂ y (f.val V x)
  refine (congrArg (fun ψ : WeakDual ℂ (Predual (embedding.{w}.obj X) (embedding.{w}.obj Y)) => ψ c)
    he.symm).trans ?_
  change inner ℂ v ((BUSum.amplify.{w} f).val V u) = _
  rw [show v = lp.single 2 PUnit.unit y from rfl, lp.inner_single_left,
    BUSum.amplify_apply, show u = lp.single 2 PUnit.unit x from rfl, lp.single_apply_self]

end Wormholes.TracePairingData.CBU
