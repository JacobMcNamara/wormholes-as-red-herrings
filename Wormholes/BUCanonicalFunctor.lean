module

public import Wormholes.BUWStarExtension
public import Wormholes.BUWeakSum

/-!
# The nondegenerate algebraic core in the baby universe category

On the one-term sums the positive cylinders act by the original
regular operators. Their common near-zero bound upgrades strong
convergence on each auxiliary space to weak-star convergence for
the chosen predual.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology Classical

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} (partitionFunction :
    PartitionFunction reflection)
  (traceFolds : bordisms.TraceFolds) (cylinders : bordisms.CylinderSemigroup) {A B : Obj}

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 65000

/-- The canonical functor from bordisms to 𝒞_BU, acting by left composition. -/
def canonicalFunctor : BordismDaggerFunctor bordisms (CBU.{w} bordisms partitionFunction traceFolds) where
  obj A := embedding.obj d[A]
  map {A B} f := embedding.map (X := d[A]) (Y := d[B]) (vNOfHS partitionFunction traceFolds (bordisms.ket
    partitionFunction f))
  comp {A B E} g f := by
    rw [← Functor.map_comp]
    apply congrArg embedding.map
    apply Subtype.ext
    funext X
    exact left_comp partitionFunction traceFolds X g f
  adjoint {A B} f := by
    rw [← Functor.map_dagger]
    apply congrArg embedding.map
    apply Subtype.ext
    funext X
    exact (left_adjoint partitionFunction traceFolds X f).symm

theorem canonicalFunctor_map (f : bordisms.Hom A B) :
    (canonicalFunctor.{w} partitionFunction traceFolds).map f =
      embedding.{w}.map (X := d[A]) (Y := d[B]) (vNOfHS partitionFunction traceFolds (bordisms.ket
        partitionFunction f)) := rfl

private theorem cylinder_strong_on_singleton (A V : Obj) (x : (BUSum.singleton.{w} d[A]).overlapSpace V) :
    Tendsto (fun t => ((canonicalFunctor.{w} partitionFunction traceFolds).map (cylinders.cyl A t)).val.val V x)
      (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  let i := lp.singleContinuousLinearMap ℂ (fun _ : PUnit.{w+1} => bordisms.HSHom partitionFunction V A) 2
    PUnit.unit
  have e (y : (BUSum.singleton.{w} d[A]).overlapSpace V) : i (y PUnit.unit) = y := by
    apply lp.ext
    funext j
    cases j
    exact lp.single_apply_self _ _ _
  have h := i.continuous.continuousAt.tendsto.comp
    (left_cylinder_strong partitionFunction traceFolds cylinders V A (x PUnit.unit))
  rw [e] at h
  exact h.congr' (Eventually.of_forall fun t => e _)

/-- The cylinders tend to the identity in the weak-star topology of 𝒞_BU. -/
theorem canonicalFunctor_nondegenerate :
    (canonicalFunctor.{w} partitionFunction traceFolds).Nondegenerate presentation cylinders := by
  intro A
  obtain ⟨M,hM,hb⟩ := left_cylinder_uniform_bound partitionFunction traceFolds cylinders A
  apply tendsto_weak_of_strong (zero_le_one.trans hM)
  · have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hsmall := (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [hpos, hsmall] with t ht hs
    erw [canonicalFunctor_map, embedding_norm]
    exact vN_norm_le partitionFunction traceFolds (vNOfHS partitionFunction traceFolds (bordisms.ket
      partitionFunction (cylinders.cyl A t))) (hb t ht hs.le)
  · exact cylinder_strong_on_singleton.{w} partitionFunction traceFolds cylinders A

end Wormholes.TracePairingData.CBU
