module

public import Wormholes.TransposeLaws
public import Wormholes.HSProjectorLaws

/-!
# Transpose preserves minimal regular projections

Every subprojection of a represented projection is itself represented.
Pulling that representative back through transpose transports its projection
and support equations, so minimality is preserved.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (gluing : boundaryOps.Gluing)

include gluing

/-- Transpose carries a represented projection to a represented projection. -/
theorem transpose_isProjector {A : Obj} (a : bordisms.HSHom partitionFunction A A)
    (ha : IsProjector partitionFunction traceFolds (regularL partitionFunction traceFolds a)) :
    IsProjector partitionFunction traceFolds (regularL partitionFunction traceFolds
      (ketBoundaryIsos.transposeEnd partitionFunction A a)) := by
  let w : (⟨A, regularL partitionFunction traceFolds a, ha⟩ : ProjectorImage bordisms partitionFunction
    traceFolds).HSProjector := ⟨a, rfl⟩
  apply regularL_isProjector partitionFunction traceFolds
  · rw [ketBoundaryIsos.transposeEnd_dagger partitionFunction traceFolds gluing]
    exact congrArg (ketBoundaryIsos.transposeEnd partitionFunction A) (w.self cylinders)
  · rw [← ketBoundaryIsos.transposeEnd_compose partitionFunction traceFolds gluing a a]
    exact congrArg (ketBoundaryIsos.transposeEnd partitionFunction A) (w.idem cylinders)

/-- The linear transpose preserves minimality of a regular projection. -/
theorem transpose_minimal {A : Obj} (a : bordisms.HSHom partitionFunction A A)
    (ha : MinimalProjector partitionFunction traceFolds (regularL partitionFunction traceFolds a)) :
    MinimalProjector partitionFunction traceFolds (regularL partitionFunction traceFolds
      (ketBoundaryIsos.transposeEnd partitionFunction A a)) := by
  let t := ketBoundaryIsos.transposeEnd partitionFunction A
  have hzero (B : Obj) : regularL partitionFunction traceFolds (0 : bordisms.HSHom partitionFunction B B) =
    0 := by
    funext X
    simp only [regularL, map_zero, Pi.zero_apply]
  have hta : IsProjector partitionFunction traceFolds (regularL partitionFunction traceFolds (t a)) :=
    ketBoundaryIsos.transpose_isProjector partitionFunction traceFolds gluing a ha.1
  refine ⟨hta, ?_, ?_⟩
  · intro hz
    have hta0 : t a = 0 := regularL_injective partitionFunction traceFolds cylinders (hz.trans (hzero _).symm)
    have ha0 : a = 0 := t.injective (hta0.trans (map_zero t).symm)
    exact ha.2.1 (ha0 ▸ hzero A)
  · intro q hq hqa hqne
    let b := t.symm (q (kets.bar A) (t a))
    have htb : t b = q (kets.bar A) (t a) := t.apply_symm_apply _
    have hb : regularL partitionFunction traceFolds (t b) = q := by
      rw [htb]
      exact projector_subvector partitionFunction traceFolds hq hqa hta rfl
    let w : (⟨kets.bar A, q, hq⟩ : ProjectorImage bordisms partitionFunction traceFolds).HSProjector := ⟨t b, hb⟩
    have hbself : bordisms.dagger partitionFunction b = b := by
      apply t.injective
      calc
        t (bordisms.dagger partitionFunction b) = bordisms.dagger partitionFunction (t b) :=
          (ketBoundaryIsos.transposeEnd_dagger partitionFunction traceFolds gluing b).symm
        _ = t b := w.self cylinders
    have hbidem : compose partitionFunction traceFolds A A A b b = b := by
      apply t.injective
      calc
        t (compose partitionFunction traceFolds A A A b b) = compose partitionFunction traceFolds _ _ _ (t b)
          (t b) :=
          ketBoundaryIsos.transposeEnd_compose partitionFunction traceFolds gluing b b
        _ = t b := w.idem cylinders
    have hbp : IsProjector partitionFunction traceFolds (regularL partitionFunction traceFolds b) :=
      regularL_isProjector partitionFunction traceFolds hbself hbidem
    have hab : compose partitionFunction traceFolds A A A a b = b := by
      apply t.injective
      rw [ketBoundaryIsos.transposeEnd_compose partitionFunction traceFolds gluing b a]
      change regularL partitionFunction traceFolds (t b) (kets.bar A) (t a) = t b
      rw [hb, htb]
    have hba : Under (regularL partitionFunction traceFolds b) (regularL partitionFunction traceFolds a) := by
      intro X x
      change compose partitionFunction traceFolds X A A a (compose partitionFunction traceFolds X A A b x) =
        compose partitionFunction traceFolds X A A b x
      rw [← compose_assoc partitionFunction traceFolds, hab]
    have hbne : regularL partitionFunction traceFolds b ≠ 0 := by
      intro hz
      have hb0 : b = 0 := regularL_injective partitionFunction traceFolds cylinders (hz.trans (hzero A).symm)
      apply hqne
      rw [← hb, hb0, map_zero]
      exact hzero _
    have hbeq : b = a := regularL_injective partitionFunction traceFolds cylinders (ha.2.2 _ hbp hba hbne)
    rw [← hb, hbeq]

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
