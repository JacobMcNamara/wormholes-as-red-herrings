module

public import Wormholes.KetBoundaryIsos
public import Wormholes.BoundaryGluing

/-!
# Boundary identifications on completed spaces of bordisms

A bijective relabeling preserving the closed Gram pairing induces a
unitary at each incoming boundary. The gluing law gives right linearity,
and positive collars then place the resulting uniformly bounded family
in the double commutant. Identity, composition and tensor equations on
bordisms extend to the completed spaces.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos

universe i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps.{i} kets}
  (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction : PartitionFunction reflection)
  {A B C E X Y : Obj}

theorem post_kernel (u : boundaryOps.Iso A B) (f g : bordisms.Hom X A) :
    (bordisms.homKernel partitionFunction X A).value f g =
      (bordisms.homKernel partitionFunction X B).value (ketBoundaryIsos.postEquiv u f)
        (ketBoundaryIsos.postEquiv u g) := by
  rw [bordisms.homKernel_value, bordisms.homKernel_value, ketBoundaryIsos.postEquiv_apply,
    ketBoundaryIsos.postEquiv_apply,
    ketBoundaryIsos.tracePairing_post]

/-- Relabel the outgoing boundary of any completed bordism. -/
def postUnitary (X : Obj) (u : boundaryOps.Iso A B) : bordisms.HSHom partitionFunction X A ≃ₗᵢ[ℂ]
    bordisms.HSHom partitionFunction X B :=
  (bordisms.homKernel partitionFunction X A).relabelUnitary (bordisms.homKernel partitionFunction X B)
    (ketBoundaryIsos.postEquiv u) (ketBoundaryIsos.postEquiv u).surjective (ketBoundaryIsos.post_kernel
      partitionFunction u)

@[simp]
theorem postUnitary_ket (u : boundaryOps.Iso A B) (f : bordisms.Hom X A) :
    ketBoundaryIsos.postUnitary partitionFunction X u (bordisms.ket partitionFunction f) =
      bordisms.ket partitionFunction (boundaryOps.post u f) :=
  (bordisms.homKernel partitionFunction X A).relabelUnitary_ket (bordisms.homKernel partitionFunction X B)
    (ketBoundaryIsos.postEquiv u) (ketBoundaryIsos.postEquiv u).surjective (ketBoundaryIsos.post_kernel
      partitionFunction u) f

/-- A relabeling fixing all incoming bordisms fixes the completed space. -/
theorem postUnitary_id (u : boundaryOps.Iso A A) (hu : ∀ f : bordisms.Hom X A, boundaryOps.post u f = f)
    (x : bordisms.HSHom partitionFunction X A) : ketBoundaryIsos.postUnitary partitionFunction X u x = x := by
  induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => rw [map_add, hx, hy]
  | hsmul c x hx => rw [map_smul, hx]
  | hket f => rw [ketBoundaryIsos.postUnitary_ket, hu]

/-- A composite identification acts by the composite of its two unitaries. -/
theorem postUnitary_mul (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) (w : boundaryOps.Iso A C)
    (hw : ∀ f : bordisms.Hom X A, boundaryOps.post w f = boundaryOps.post u (boundaryOps.post v f))
    (x : bordisms.HSHom partitionFunction X A) :
    ketBoundaryIsos.postUnitary partitionFunction X w x = ketBoundaryIsos.postUnitary partitionFunction X u
      (ketBoundaryIsos.postUnitary partitionFunction X v x) := by
  induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]
  | hket f => rw [ketBoundaryIsos.postUnitary_ket, ketBoundaryIsos.postUnitary_ket,
      ketBoundaryIsos.postUnitary_ket, hw]

/-- Relabeling an output commutes with gluing on the incoming side. -/
theorem postUnitary_compose (gluing : boundaryOps.Gluing) (traceFolds : bordisms.TraceFolds)
    (u : boundaryOps.Iso A B)
    (g : bordisms.HSHom partitionFunction X A) (f : bordisms.HSHom partitionFunction Y X) :
    ketBoundaryIsos.postUnitary partitionFunction Y u (compose partitionFunction traceFolds Y X A g f) =
      compose partitionFunction traceFolds Y X B (ketBoundaryIsos.postUnitary partitionFunction X u g) f := by
  induction g using (bordisms.homKernel partitionFunction X A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket g =>
    induction f using (bordisms.homKernel partitionFunction Y X).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
    | hket f =>
      rw [compose_ket, ketBoundaryIsos.postUnitary_ket, ketBoundaryIsos.postUnitary_ket, compose_ket,
        gluing.post_comp]

/-- Parallel identifications act componentwise on completed tensor products. -/
theorem postUnitary_tensor (u : boundaryOps.Iso A B) (v : boundaryOps.Iso C E)
    (hu : ∀ (f : bordisms.Hom X A) (g : bordisms.Hom Y C),
      boundaryOps.post (boundaryOps.pair u v) (disjointUnion.pair f g) = disjointUnion.pair
        (boundaryOps.post u f) (boundaryOps.post v g))
    (x : bordisms.HSHom partitionFunction X A) (y : bordisms.HSHom partitionFunction Y C) :
    ketBoundaryIsos.postUnitary partitionFunction (disjointUnion.obj X Y) (boundaryOps.pair u v)
      (disjointUnion.tensor partitionFunction X A Y C x y) =
      disjointUnion.tensor partitionFunction X B Y E (ketBoundaryIsos.postUnitary partitionFunction X u x)
        (ketBoundaryIsos.postUnitary partitionFunction Y v y) := by
  induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    induction y using (bordisms.homKernel partitionFunction Y C).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
    | hket g =>
      rw [disjointUnion.tensor_ket, ketBoundaryIsos.postUnitary_ket, ketBoundaryIsos.postUnitary_ket,
        ketBoundaryIsos.postUnitary_ket,
        disjointUnion.tensor_ket, hu]

/-- All incoming boundaries at once. -/
def postFamily (u : boundaryOps.Iso A B) : bordisms.LeftFamily partitionFunction A B := fun X =>
  (ketBoundaryIsos.postUnitary partitionFunction X u).toContinuousLinearEquiv.toContinuousLinearMap

theorem postFamily_apply (u : boundaryOps.Iso A B) (X : Obj) (x : bordisms.HSHom partitionFunction X A) :
    ketBoundaryIsos.postFamily partitionFunction u X x = ketBoundaryIsos.postUnitary partitionFunction X u x :=
      rfl

@[simp]
theorem postFamily_ket (u : boundaryOps.Iso A B) (f : bordisms.Hom X A) :
    ketBoundaryIsos.postFamily partitionFunction u X (bordisms.ket partitionFunction f) =
      bordisms.ket partitionFunction (boundaryOps.post u f) :=
  ketBoundaryIsos.postUnitary_ket partitionFunction u f

/-- The relabeling family belongs to the regular double commutant. -/
theorem postFamily_mem (gluing : boundaryOps.Gluing) (traceFolds : bordisms.TraceFolds)
    (u : boundaryOps.Iso A B) :
    InBicommutant partitionFunction traceFolds (ketBoundaryIsos.postFamily partitionFunction u) := by
  apply (inBicommutant_iff partitionFunction traceFolds cylinders).mpr
  refine ⟨⟨1, fun X => ?_⟩, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [ketBoundaryIsos.postFamily_apply, LinearIsometryEquiv.norm_map, one_mul]
  · intro Y X f g
    exact ketBoundaryIsos.postUnitary_compose partitionFunction gluing traceFolds u g f

end Wormholes.TracePairingData.BoundaryOps.KetBoundaryIsos
