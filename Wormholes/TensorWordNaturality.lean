module

public import Wormholes.TensorWords
public import Wormholes.ProjectorTraceInequality
public import Wormholes.KetCoordinates
public import Wormholes.BoundaryOperators

/-!
# Naturality on tensor powers in the completed arrow spaces

The geometric permutation law is multilinear after passage to kets.
Extending it one coordinate at a time allows the repeated input to be
a regular representative of a minimal projection.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}

namespace BoundaryOps
variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

namespace KetBoundaryIsos

theorem word_naturality (n : ℕ) (σ : Equiv.Perm (Fin n))
    (u : boundaryOps.Iso (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n))
    (hu : ∀ (f : Fin n → bordisms.Hom A A)
      (x : bordisms.Hom (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)),
      boundaryOps.post u (bordisms.comp (disjointUnion.word spatial A n f) x) =
        bordisms.comp (disjointUnion.word spatial A n (f ∘ σ.symm)) (boundaryOps.post u x))
    (v : Fin n → bordisms.HSHom partitionFunction A A)
    (x : bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A n)
      (disjointUnion.powerObj spatial A n)) :
    ketBoundaryIsos.postUnitary partitionFunction _ u (compose partitionFunction traceFolds _ _ _
      (disjointUnion.hilbertWord spatial A partitionFunction n v) x) =
      compose partitionFunction traceFolds _ _ _ (disjointUnion.hilbertWord spatial A partitionFunction n
        (v ∘ σ.symm)) (ketBoundaryIsos.postUnitary partitionFunction _ u x) := by
  let V := disjointUnion.powerObj spatial A n
  let r := ketBoundaryIsos.postUnitary partitionFunction V u
  let m := compose partitionFunction traceFolds V V V
  let l := r.toContinuousLinearEquiv.toContinuousLinearMap.comp (m.flip x)
  let t := m.flip (r x)
  refine (bordisms.homKernel partitionFunction A A).eq_of_ket_coordinates
    (fun v : Fin n → bordisms.HSHom partitionFunction A A => l (disjointUnion.hilbertWord spatial A
      partitionFunction n v))
    (fun v : Fin n → bordisms.HSHom partitionFunction A A => t (disjointUnion.hilbertWord spatial A
      partitionFunction n (v ∘ σ.symm))) ?_ ?_ ?_ v
  · intro w j
    obtain ⟨L, hL⟩ := disjointUnion.hilbertWord_update spatial A partitionFunction n w j
    refine ⟨l.comp L, fun z => ?_⟩
    rw [hL]
    rfl
  · intro w j
    obtain ⟨L, hL⟩ := disjointUnion.hilbertWord_update spatial A partitionFunction n (w ∘ σ.symm) (σ j)
    refine ⟨t.comp L, fun z => ?_⟩
    have he : Function.update w j z ∘ σ.symm = Function.update (w ∘ σ.symm) (σ j) z := by
      funext i
      simp only [Function.comp_apply, Function.update_apply, Equiv.symm_apply_eq]
    rw [he, hL]
    rfl
  · intro f
    change ketBoundaryIsos.postUnitary partitionFunction _ u
        (compose partitionFunction traceFolds _ _ _ (disjointUnion.hilbertWord spatial A partitionFunction n
          (fun j => bordisms.ket partitionFunction (f j))) x) =
      compose partitionFunction traceFolds _ _ _ (disjointUnion.hilbertWord spatial A partitionFunction n
        (fun j => bordisms.ket partitionFunction ((f ∘ σ.symm) j)))
        (ketBoundaryIsos.postUnitary partitionFunction _ u x)
    rw [disjointUnion.hilbertWord_ket, disjointUnion.hilbertWord_ket]
    induction x using (bordisms.homKernel partitionFunction _ _).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
    | hket a =>
      change ketBoundaryIsos.postUnitary partitionFunction _ u (compose partitionFunction traceFolds _ _ _
        (bordisms.ket partitionFunction _) (bordisms.ket partitionFunction a)) =
        compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction _)
          (ketBoundaryIsos.postUnitary partitionFunction _ u (bordisms.ket partitionFunction a))
      rw [compose_ket, ketBoundaryIsos.postUnitary_ket, ketBoundaryIsos.postUnitary_ket, compose_ket, hu]

/-- A permuted tensor power is still supported by its first-leg projection. -/
theorem legL_fixes_permutation (hL : ketBoundaryIsos.partialComposition.Gluing)
    {leftFamily : bordisms.LeftFamily partitionFunction A A} (hp : IsProjector partitionFunction traceFolds
      leftFamily)
    (a : bordisms.HSHom partitionFunction A A) (ha : regularL partitionFunction traceFolds a = leftFamily)
    (n : ℕ) (σ : Equiv.Perm (Fin (n+1)))
    (u : boundaryOps.Iso (disjointUnion.powerObj spatial A (n+1)) (disjointUnion.powerObj spatial A (n+1)))
    (hu : ∀ (f : Fin (n+1) → bordisms.Hom A A)
      (x : bordisms.Hom (disjointUnion.powerObj spatial A (n+1)) (disjointUnion.powerObj spatial A (n+1))),
      boundaryOps.post u (bordisms.comp (disjointUnion.word spatial A (n+1) f) x) =
        bordisms.comp (disjointUnion.word spatial A (n+1) (f ∘ σ.symm)) (boundaryOps.post u x)) :
    ketBoundaryIsos.partialComposition.legL partitionFunction leftFamily (disjointUnion.powerObj spatial A n) _
      (ketBoundaryIsos.postUnitary partitionFunction _ u (disjointUnion.tensorPower spatial a (n+1))) =
      ketBoundaryIsos.postUnitary partitionFunction _ u (disjointUnion.tensorPower spatial a (n+1)) := by
  let B := disjointUnion.powerObj spatial A n
  let z := disjointUnion.tensorPower spatial a (n+1)
  let w := ketBoundaryIsos.postUnitary partitionFunction _ u z
  have haa : compose partitionFunction traceFolds A A A a a = a := by
    have hfix : leftFamily A a = a :=
      regularL_injective partitionFunction traceFolds cylinders ((projector_subvector partitionFunction
        traceFolds hp hp.under_self hp ha).trans ha.symm)
    exact (DFunLike.congr_fun (congrFun ha A) a).trans hfix
  have hfix : w = compose partitionFunction traceFolds _ _ _ z w := by
    have hh := ketBoundaryIsos.word_naturality partitionFunction traceFolds (n+1) σ u hu (fun _ => a) z
    change ketBoundaryIsos.postUnitary partitionFunction _ u (compose partitionFunction traceFolds _ _ _ z z) =
      compose partitionFunction traceFolds _ _ _ z w at hh
    rw [show compose partitionFunction traceFolds _ _ _ z z = z from disjointUnion.tensorPower_idem spatial
      traceFolds a haa (n+1)] at hh
    exact hh
  have hprod : w = ketBoundaryIsos.partialComposition.product partitionFunction leftFamily
    (regularL partitionFunction traceFolds (disjointUnion.tensorPower spatial a n))
    (disjointUnion.obj A B) w := by
    rw [← ha, ketBoundaryIsos.partialComposition.product_regular partitionFunction traceFolds hL]
    exact hfix
  let t := ketBoundaryIsos.partialComposition.legR partitionFunction (regularL partitionFunction traceFolds
    (disjointUnion.tensorPower spatial a n)) A (disjointUnion.obj A B) w
  have he : w = ketBoundaryIsos.partialComposition.legL partitionFunction leftFamily B (disjointUnion.obj A
    B) t := hprod
  change ketBoundaryIsos.partialComposition.legL partitionFunction leftFamily B (disjointUnion.obj A B) w = w
  rw [he, ketBoundaryIsos.partialComposition.legL_apply, ketBoundaryIsos.partialComposition.legL_apply,
    LinearIsometryEquiv.apply_symm_apply, hp.idem]

end KetBoundaryIsos
end BoundaryOps
end Wormholes.TracePairingData
