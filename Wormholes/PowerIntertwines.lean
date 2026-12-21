module

public import Wormholes.PowerProjection

/-!
# Permutations preserve projected tensor powers

Cutting off a collar reduces naturality with an arbitrary incoming boundary
to naturality on endomorphisms of the power. Density then extends the result
from kets to the full arrow space.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)

theorem power_compose (traceFolds : bordisms.TraceFolds) {A : Obj} (n : ℕ) (σ : Equiv.Perm (Fin n))
    (a : bordisms.HSHom partitionFunction A A) (X : Obj) (v : bordisms.HSHom partitionFunction X
      (disjointUnion.powerObj spatial A n)) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X ((symmetricLaws.perms A).reorder n σ)
        (compose partitionFunction traceFolds X _ _ (disjointUnion.tensorPower spatial a n) v) =
      compose partitionFunction traceFolds X _ _ (disjointUnion.tensorPower spatial a n)
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X ((symmetricLaws.perms A).reorder n
          σ) v) := by
  induction v using (bordisms.homKernel partitionFunction X _).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]
  | hket f =>
    obtain ⟨s, _, g, rfl⟩ := cylinders.cut f
    let u := (symmetricLaws.perms A).reorder n σ
    have he : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _ u
        (compose partitionFunction traceFolds _ _ _ (disjointUnion.tensorPower spatial a n)
          (bordisms.ket partitionFunction (cylinders.cyl _ s))) =
        compose partitionFunction traceFolds _ _ _ (disjointUnion.tensorPower spatial a n)
          (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _ u (bordisms.ket partitionFunction
            (cylinders.cyl _ s))) :=
      symmetricLaws.ketBoundaryIsos.word_naturality partitionFunction traceFolds n σ u ((symmetricLaws.perms
        A).natural symmetricLaws.coherent symmetricLaws.posts n σ)
        (fun _ => a) _
    change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X u (compose partitionFunction
      traceFolds X _ _ (disjointUnion.tensorPower spatial a n)
        (bordisms.ket partitionFunction (bordisms.comp (cylinders.cyl _ s) g))) =
      compose partitionFunction traceFolds X _ _ (disjointUnion.tensorPower spatial a n)
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X u (bordisms.ket partitionFunction
          (bordisms.comp (cylinders.cyl _ s) g)))
    rw [← compose_ket partitionFunction traceFolds, ← compose_assoc,
      symmetricLaws.ketBoundaryIsos.postUnitary_compose partitionFunction symmetricLaws.glue traceFolds,
      he, compose_assoc, symmetricLaws.ketBoundaryIsos.postUnitary_compose partitionFunction symmetricLaws.glue
        traceFolds]

/-- Every permutation commutes with the projection onto a power of a simple object. -/
theorem powerIntertwines (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (i : sectors.Index)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ X v, symmetricLaws.ketBoundaryIsos.postFamily partitionFunction ((symmetricLaws.perms (sectors.rep
      i).obj).reorder n σ) X
        ((symmetricLaws.powerObj sectors i n).projector X v) =
      (symmetricLaws.powerObj sectors i n).projector X
        (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction ((symmetricLaws.perms (sectors.rep
          i).obj).reorder n σ) X v) := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders (sectors.minimal i)
  intro X v
  rw [← symmetricLaws.powerRegular sectors i n a ha]
  exact symmetricLaws.power_compose traceFolds n σ a X v

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
