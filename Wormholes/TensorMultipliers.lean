module
public import Wormholes.PartialActions

/-!
# Disjoint union in the regular double commutant

The two leg actions commute, including for arrows which are only known
as bounded multipliers. No uniformity on the approximating superpositions
is required to pass the two linear identities to the limit separately.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData.TensorData.PartialComposition
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {A B C E X Y : Obj} {disjointUnion : bordisms.TensorData} (L : disjointUnion.PartialComposition)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)

variable (gluing : L.Gluing)

/-- Joint action on a space with the two designated outgoing boundaries. -/
def product (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E) :
    bordisms.LeftFamily partitionFunction (disjointUnion.obj A C) (disjointUnion.obj B E) :=
  fun X => (L.legL partitionFunction leftFamily₁ E X).comp (L.legR partitionFunction leftFamily₂ A X)

include gluing cylinders in
theorem product_inBicommutant {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hU : InBicommutant partitionFunction
      traceFolds leftFamily₂) :
    InBicommutant partitionFunction traceFolds (L.product partitionFunction leftFamily₁ leftFamily₂) :=
  inBicommutant_comp partitionFunction traceFolds (L.legR_inBicommutant partitionFunction traceFolds cylinders
    gluing hU A) (L.legL_inBicommutant partitionFunction traceFolds cylinders gluing hT E)

include gluing cylinders in
theorem legs_commute {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hU : InBicommutant partitionFunction
      traceFolds leftFamily₂) (X : Obj)
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj A C)) :
    L.legL partitionFunction leftFamily₁ E X (L.legR partitionFunction leftFamily₂ A X x) =
      L.legR partitionFunction leftFamily₂ B X (L.legL partitionFunction leftFamily₁ C X x) := by
  refine L.legL_identity partitionFunction traceFolds cylinders hT E C (ContinuousLinearMap.id ℂ _)
    (L.legR partitionFunction leftFamily₂ B X)
    (L.legR partitionFunction leftFamily₂ A X x) x ?_
  intro f
  let F := regularL partitionFunction traceFolds (bordisms.ket partitionFunction f)
  refine L.legR_identity partitionFunction traceFolds cylinders hU A B (L.legL partitionFunction F E X)
    (ContinuousLinearMap.id ℂ _)
    x (L.legL partitionFunction F C X x) ?_
  intro g
  simp only [ContinuousLinearMap.id_apply]
  induction x using (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hket x =>
    change L.legL partitionFunction F E X (L.legR partitionFunction (regularL partitionFunction traceFolds
      (bordisms.ket partitionFunction g)) A X (bordisms.ket partitionFunction x)) =
      L.legR partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction g)) B X
        (L.legL partitionFunction F C X (bordisms.ket partitionFunction x))
    unfold F
    rw [legR_ket, legL_ket, legL_ket, legR_ket, gluing.composeLeft_composeRight, gluing.composeRight_composeLeft]

include gluing in
theorem product_ket (f : bordisms.Hom A B) (g : bordisms.Hom C E) :
    L.product partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f))
      (regularL partitionFunction traceFolds (bordisms.ket partitionFunction g)) =
      regularL partitionFunction traceFolds (bordisms.ket partitionFunction (disjointUnion.pair f g)) := by
  funext X
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction X (disjointUnion.obj A
    C)).dense_span_ket
  rintro _ ⟨x, rfl⟩
  change L.legL partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f)) E X
      (L.legR partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction g)) A X
        (bordisms.ket partitionFunction x)) =
    left partitionFunction traceFolds X (disjointUnion.pair f g) (bordisms.ket partitionFunction x)
  rw [legR_ket, legL_ket, left_ket, gluing.composeLeft_composeRight]

include gluing in
theorem product_regular (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction C E) :
    L.product partitionFunction (regularL partitionFunction traceFolds f)
      (regularL partitionFunction traceFolds g) =
      regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction A B C E f g) := by
  funext X
  ext x
  simp only [product, ContinuousLinearMap.comp_apply, legL_apply, legR_apply, regularL]
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    induction g using (bordisms.homKernel partitionFunction C E).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
    | hsmul c a ha => simp only [map_smul, smul_apply, ha]
    | hket g =>
      change L.product partitionFunction (regularL partitionFunction traceFolds (bordisms.ket partitionFunction
        f)) (regularL partitionFunction traceFolds (bordisms.ket partitionFunction g)) X x =
        regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction A B C E
          (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g)) X x
      rw [product_ket L partitionFunction traceFolds gluing, disjointUnion.tensor_ket]

end Wormholes.TracePairingData.TensorData.PartialComposition
