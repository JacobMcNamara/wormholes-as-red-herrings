module

public import Wormholes.UnitArrows
public import Wormholes.ProjectorProduct

/-!
# Tensor words on the regular Hilbert spaces

The empty word has the empty bordism as its ket. A word on a positive
number of letters is right-associated, retaining the final empty component.
Every coordinate is a bounded linear map with the others held fixed.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}

namespace TensorData
variable (disjointUnion : bordisms.TensorData) (spatial : bordisms.SpatialData) (A : Obj)

/-- The right-associated boundary with an explicit empty end. -/
def powerObj : ℕ → Obj
  | 0 => spatial.empty
  | n+1 => disjointUnion.obj A (powerObj n)

def word : (n : ℕ) → (Fin n → bordisms.Hom A A) →
    bordisms.Hom (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)
  | 0, _ => spatial.closed.symm 1
  | n+1, f => disjointUnion.pair (f 0) (word n (fun j => f j.succ))

variable (partitionFunction : PartitionFunction reflection)

def hilbertWord : (n : ℕ) → (Fin n → bordisms.HSHom partitionFunction A A) →
    bordisms.HSHom partitionFunction (disjointUnion.powerObj spatial A n) (disjointUnion.powerObj spatial A n)
  | 0, _ => spatial.emptyKet partitionFunction
  | n+1, x => disjointUnion.tensor partitionFunction A A _ _ (x 0) (hilbertWord n (fun j => x j.succ))

theorem hilbertWord_ket (n : ℕ) (f : Fin n → bordisms.Hom A A) :
    disjointUnion.hilbertWord spatial A partitionFunction n (fun j => bordisms.ket partitionFunction (f j)) =
      bordisms.ket partitionFunction (disjointUnion.word spatial A n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hilbertWord, word, ih (fun j => f j.succ), disjointUnion.tensor_ket]
    rfl

theorem hilbertWord_update (n : ℕ) (x : Fin n → bordisms.HSHom partitionFunction A A) (j : Fin n) :
    ∃ L : bordisms.HSHom partitionFunction A A →L[ℂ] bordisms.HSHom partitionFunction (disjointUnion.powerObj
      spatial A n) (disjointUnion.powerObj spatial A n),
      ∀ z, disjointUnion.hilbertWord spatial A partitionFunction n (Function.update x j z) = L z := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · refine ⟨(disjointUnion.tensor partitionFunction A A _ _).flip (disjointUnion.hilbertWord spatial A
        partitionFunction n (fun k => x k.succ)), ?_⟩
      intro z
      simp only [hilbertWord, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _)]
      rfl
    · obtain ⟨L, hL⟩ := ih (fun j => x j.succ) k
      refine ⟨(disjointUnion.tensor partitionFunction A A _ _ (x 0)).comp L, ?_⟩
      intro z
      have he : (fun i : Fin n => Function.update x k.succ z i.succ) =
          Function.update (fun i => x i.succ) k z := by
        ext i
        simp only [Function.update_apply, Fin.succ_inj]
      rw [hilbertWord, Function.update_of_ne (Fin.succ_ne_zero _).symm, he, hL]
      rfl

variable {A partitionFunction}

/-- Tensor powers of a single Hilbert arrow. -/
def tensorPower (a : bordisms.HSHom partitionFunction A A) (n : ℕ) :=
  disjointUnion.hilbertWord spatial A partitionFunction n (fun _ => a)

theorem tensorPower_succ (a : bordisms.HSHom partitionFunction A A) (n : ℕ) :
    disjointUnion.tensorPower spatial a (n+1) =
      disjointUnion.tensor partitionFunction A A (disjointUnion.powerObj spatial A n)
        (disjointUnion.powerObj spatial A n) a (disjointUnion.tensorPower spatial a n) := rfl

theorem tensorPower_idem (traceFolds : bordisms.TraceFolds) (a : bordisms.HSHom partitionFunction A A)
    (ha : compose partitionFunction traceFolds A A A a a = a)
    (n : ℕ) :
    compose partitionFunction traceFolds _ _ _ (disjointUnion.tensorPower spatial a n)
      (disjointUnion.tensorPower spatial a n) = disjointUnion.tensorPower spatial a n := by
  induction n with
  | zero => exact spatial.unit_left partitionFunction traceFolds _
  | succ n ih =>
    change compose partitionFunction traceFolds (disjointUnion.obj A (disjointUnion.powerObj spatial A n))
      (disjointUnion.obj A (disjointUnion.powerObj spatial A n))
      (disjointUnion.obj A (disjointUnion.powerObj spatial A n)) (disjointUnion.tensor partitionFunction _
        _ _ _ a (disjointUnion.tensorPower spatial a n))
        (disjointUnion.tensor partitionFunction _ _ _ _ a (disjointUnion.tensorPower spatial a n)) = _
    rw [← disjointUnion.tensor_interchange, ha, ih]
    rfl

end TensorData
end Wormholes.TracePairingData
