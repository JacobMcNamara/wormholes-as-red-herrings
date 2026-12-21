module
public import Wormholes.PartialComposition
public import Wormholes.StrongIdentity
public import Wormholes.VonNeumannCategory

/-!
# Acting on one boundary of a disjoint union

Rotations expose the desired leg to an arbitrary multiplier. The analytic
extension of each partial gluing is again a double-commutant arrow.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData.TensorData.PartialComposition
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {A B C E X Y : Obj} {disjointUnion : bordisms.TensorData} (L : disjointUnion.PartialComposition)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)


def legL (leftFamily : bordisms.LeftFamily partitionFunction A B) (C : Obj) :
    bordisms.LeftFamily partitionFunction (disjointUnion.obj A C) (disjointUnion.obj B C) := fun X =>
  (L.rightOutputUnitary partitionFunction X B C).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((leftFamily (L.inputWithRightDual X C)).comp (L.rightOutputUnitary partitionFunction X A
      C).toContinuousLinearEquiv.toContinuousLinearMap)

theorem legL_apply (leftFamily : bordisms.LeftFamily partitionFunction A B) (C X : Obj)
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj A C)) :
    L.legL partitionFunction leftFamily C X x = (L.rightOutputUnitary partitionFunction X B C).symm (leftFamily
      (L.inputWithRightDual X C) (L.rightOutputUnitary partitionFunction X A C x)) := rfl

theorem legL_norm (leftFamily : bordisms.LeftFamily partitionFunction A B) (C X : Obj) :
    ‖L.legL partitionFunction leftFamily C X‖ ≤ ‖leftFamily (L.inputWithRightDual X C)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [legL_apply, LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using
    (leftFamily (L.inputWithRightDual X C)).le_opNorm (L.rightOutputUnitary partitionFunction X A C x)

theorem legL_ket (f : bordisms.Hom A B) (x : bordisms.Hom X (disjointUnion.obj A C)) :
    L.legL partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f)) C X
      (bordisms.ket partitionFunction x) = bordisms.ket partitionFunction (L.composeLeft f x) := by
  rw [legL_apply, L.rightOutputUnitary_ket]
  simp only [regularL, compose_ket, L.rightOutputUnitary_symm_ket, composeLeft]

include cylinders in
theorem legL_identity {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {leftFamily : bordisms.LeftFamily partitionFunction A B} (hT : InBicommutant partitionFunction traceFolds
      leftFamily) (C E : Obj)
    (U : bordisms.HSHom partitionFunction X (disjointUnion.obj B C) →L[ℂ] W)
    (V : bordisms.HSHom partitionFunction Y (disjointUnion.obj B E) →L[ℂ] W)
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj A C)) (y : bordisms.HSHom partitionFunction Y
      (disjointUnion.obj A E))
    (h : ∀ f : bordisms.Hom A B, U (L.legL partitionFunction (regularL partitionFunction traceFolds
      (bordisms.ket partitionFunction f)) C X x) =
      V (L.legL partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f))
        E Y y)) :
    U (L.legL partitionFunction leftFamily C X x) = V (L.legL partitionFunction leftFamily E Y y) :=
  strong_identity partitionFunction traceFolds cylinders hT
    (U.comp (L.rightOutputUnitary partitionFunction X B C).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (V.comp (L.rightOutputUnitary partitionFunction Y B E).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (L.rightOutputUnitary partitionFunction X A C x) (L.rightOutputUnitary partitionFunction Y A E y) h

include cylinders in
theorem legL_inBicommutant (gluing : L.Gluing) {leftFamily : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) (C : Obj) : InBicommutant partitionFunction
      traceFolds (L.legL partitionFunction leftFamily C) := by
  apply (inBicommutant_iff partitionFunction traceFolds cylinders).mpr
  obtain ⟨M, hM⟩ := hT.1
  refine ⟨⟨M, fun X => (L.legL_norm partitionFunction leftFamily C X).trans (hM _)⟩, ?_⟩
  intro Y X y x
  change L.legL partitionFunction leftFamily C Y (compose partitionFunction traceFolds Y X (disjointUnion.obj
    A C) x y) =
    compose partitionFunction traceFolds Y X (disjointUnion.obj B C) (L.legL partitionFunction leftFamily C
      X x) y
  refine L.legL_identity partitionFunction traceFolds cylinders hT C C (ContinuousLinearMap.id ℂ _)
    ((compose partitionFunction traceFolds Y X (disjointUnion.obj B C)).flip y)
      (compose partitionFunction traceFolds Y X (disjointUnion.obj A C) x y) x ?_
  intro f
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  induction x using (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket x =>
    induction y using (bordisms.homKernel partitionFunction Y X).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
    | hket y =>
      change L.legL partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction
        f)) C Y
          (compose partitionFunction traceFolds Y X (disjointUnion.obj A C) (bordisms.ket partitionFunction x)
            (bordisms.ket partitionFunction y)) =
        compose partitionFunction traceFolds Y X (disjointUnion.obj B C)
          (L.legL partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction
            f)) C X (bordisms.ket partitionFunction x)) (bordisms.ket partitionFunction y)
      rw [compose_ket, legL_ket, legL_ket, compose_ket, gluing.composeLeft_comp]


def legR (leftFamily : bordisms.LeftFamily partitionFunction A B) (C : Obj) :
    bordisms.LeftFamily partitionFunction (disjointUnion.obj C A) (disjointUnion.obj C B) := fun X =>
  (L.leftOutputUnitary partitionFunction X C B).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((leftFamily (L.inputWithLeftDual X C)).comp (L.leftOutputUnitary partitionFunction X C
      A).toContinuousLinearEquiv.toContinuousLinearMap)

theorem legR_apply (leftFamily : bordisms.LeftFamily partitionFunction A B) (C X : Obj)
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj C A)) :
    L.legR partitionFunction leftFamily C X x = (L.leftOutputUnitary partitionFunction X C B).symm (leftFamily
      (L.inputWithLeftDual X C) (L.leftOutputUnitary partitionFunction X C A x)) := rfl

theorem legR_norm (leftFamily : bordisms.LeftFamily partitionFunction A B) (C X : Obj) :
    ‖L.legR partitionFunction leftFamily C X‖ ≤ ‖leftFamily (L.inputWithLeftDual X C)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [legR_apply, LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using
    (leftFamily (L.inputWithLeftDual X C)).le_opNorm (L.leftOutputUnitary partitionFunction X C A x)

theorem legR_ket (f : bordisms.Hom A B) (x : bordisms.Hom X (disjointUnion.obj C A)) :
    L.legR partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f)) C X
      (bordisms.ket partitionFunction x) = bordisms.ket partitionFunction (L.composeRight f x) := by
  rw [legR_apply, L.leftOutputUnitary_ket]
  simp only [regularL, compose_ket, L.leftOutputUnitary_symm_ket, composeRight]

include cylinders in
theorem legR_identity {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {leftFamily : bordisms.LeftFamily partitionFunction A B} (hT : InBicommutant partitionFunction traceFolds
      leftFamily) (C E : Obj)
    (U : bordisms.HSHom partitionFunction X (disjointUnion.obj C B) →L[ℂ] W)
    (V : bordisms.HSHom partitionFunction Y (disjointUnion.obj E B) →L[ℂ] W)
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj C A)) (y : bordisms.HSHom partitionFunction Y
      (disjointUnion.obj E A))
    (h : ∀ f : bordisms.Hom A B, U (L.legR partitionFunction (regularL partitionFunction traceFolds
      (bordisms.ket partitionFunction f)) C X x) =
      V (L.legR partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f))
        E Y y)) :
    U (L.legR partitionFunction leftFamily C X x) = V (L.legR partitionFunction leftFamily E Y y) :=
  strong_identity partitionFunction traceFolds cylinders hT
    (U.comp (L.leftOutputUnitary partitionFunction X C B).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (V.comp (L.leftOutputUnitary partitionFunction Y E B).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (L.leftOutputUnitary partitionFunction X C A x) (L.leftOutputUnitary partitionFunction Y E A y) h

include cylinders in
theorem legR_inBicommutant (gluing : L.Gluing) {leftFamily : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) (C : Obj) : InBicommutant partitionFunction
      traceFolds (L.legR partitionFunction leftFamily C) := by
  apply (inBicommutant_iff partitionFunction traceFolds cylinders).mpr
  obtain ⟨M, hM⟩ := hT.1
  refine ⟨⟨M, fun X => (L.legR_norm partitionFunction leftFamily C X).trans (hM _)⟩, ?_⟩
  intro Y X y x
  change L.legR partitionFunction leftFamily C Y (compose partitionFunction traceFolds Y X (disjointUnion.obj
    C A) x y) =
    compose partitionFunction traceFolds Y X (disjointUnion.obj C B) (L.legR partitionFunction leftFamily C
      X x) y
  refine L.legR_identity partitionFunction traceFolds cylinders hT C C (ContinuousLinearMap.id ℂ _)
    ((compose partitionFunction traceFolds Y X (disjointUnion.obj C B)).flip y)
      (compose partitionFunction traceFolds Y X (disjointUnion.obj C A) x y) x ?_
  intro f
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  induction x using (bordisms.homKernel partitionFunction X (disjointUnion.obj C A)).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket x =>
    induction y using (bordisms.homKernel partitionFunction Y X).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
    | hket y =>
      change L.legR partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction
        f)) C Y
          (compose partitionFunction traceFolds Y X (disjointUnion.obj C A) (bordisms.ket partitionFunction x)
            (bordisms.ket partitionFunction y)) =
        compose partitionFunction traceFolds Y X (disjointUnion.obj C B)
          (L.legR partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction
            f)) C X (bordisms.ket partitionFunction x)) (bordisms.ket partitionFunction y)
      rw [compose_ket, legR_ket, legR_ket, compose_ket, gluing.composeRight_comp]

end Wormholes.TracePairingData.TensorData.PartialComposition
