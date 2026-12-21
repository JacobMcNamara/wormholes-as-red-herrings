module

public import Wormholes.FiberChannel
public import Wormholes.GenStructuralPost
public import Wormholes.TensoratorComponentSymmetry
public import Wormholes.FiberPureEven

/-!
# Graded symmetry of the completed tensor product

The channel exchange equations give the geometric swap on generators.
Continuity extends the identity to the two homogeneous subspaces.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (tensorators : symmetricLaws.TensoratorMatrices sectors) (unitorLaws : boundaryOps.UnitorLaws)
    (twistLaws : boundaryOps.TwistLaws)
  (hT : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws)

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

attribute [local irreducible] fiberPure fiberGrade SectorRepresentatives.fiberPost
set_option allowUnsafeReducibility true
attribute [local reducible] identityProjector TensorData.PartialComposition.tensorObj

include hT

/-- Exchange of arbitrary supported column generators. -/
theorem fiberPure_swap_basisTensor {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction
    traceFolds}
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (f : sectors.rep i ⟶ X)
      (g : sectors.rep j ⟶ Y) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.swap X.obj Y.obj)
        (symmetricLaws.fiberPure sectors tensorators X.obj Y.obj (sectors.basisTensor cylinders a f)
          (sectors.basisTensor cylinders b g)) =
      symmetricLaws.exchangeSign sectors twistLaws i j •
        symmetricLaws.fiberPure sectors tensorators Y.obj X.obj (sectors.basisTensor cylinders b g)
          (sectors.basisTensor cylinders a f) := by
  let s := Finset.univ.image (symmetricLaws.outputSector sectors i j) ∪ Finset.univ.image
    (symmetricLaws.outputSector sectors j i)
  have hs : ∀ p : symmetricLaws.FusionBasisIndex sectors i j, symmetricLaws.outputSector sectors i j p ∈ s := by
    intro p
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  have hs' : ∀ p : symmetricLaws.FusionBasisIndex sectors j i, symmetricLaws.outputSector sectors j i p ∈ s := by
    intro p
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  rw [symmetricLaws.fiberPure_tensoratorComponents sectors tensorators a b f g s hs,
    symmetricLaws.fiberPure_tensoratorComponents sectors tensorators b a g f s hs']
  erw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  erw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  erw [symmetricLaws.post_swap_basisTensor sectors z f g, ← Category.assoc,
    symmetricLaws.tensoratorComponent_exchange sectors tensorators unitorLaws twistLaws hT, Linear.smul_comp,
      sectors.basisTensor_smul]

/-- The generator exchange law for unrestricted boundary targets. -/
theorem fiberPure_swap_basic (A B : Obj) (d : sectors.BasisTensorIndex cylinders A)
    (e : sectors.BasisTensorIndex cylinders B) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.swap A B)
        (symmetricLaws.fiberPure sectors tensorators A B (sectors.basic cylinders A d)
          (sectors.basic cylinders B e)) =
      symmetricLaws.exchangeSign sectors twistLaws d.1 e.1 • symmetricLaws.fiberPure sectors tensorators B A
        (sectors.basic cylinders B e) (sectors.basic cylinders A d) :=
  symmetricLaws.fiberPure_swap_basisTensor sectors tensorators unitorLaws twistLaws hT d.2.1 e.2.1 d.2.2 e.2.2

private theorem fiberPure_swap_basic_of_sign (A B : Obj) (p q : Bool)
    (d : sectors.BasisTensorIndex cylinders A) (e : sectors.BasisTensorIndex cylinders B) (r s : Bool)
    (hr : symmetricLaws.sign twistLaws sectors d.1 = if r then -1 else 1)
    (hs : symmetricLaws.sign twistLaws sectors e.1 = if s then -1 else 1) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.swap A B)
        (symmetricLaws.fiberPure sectors tensorators A B ((symmetricLaws.fiberGrade sectors twistLaws
          A).component p (sectors.basic cylinders A d))
          ((symmetricLaws.fiberGrade sectors twistLaws B).component q (sectors.basic cylinders B e))) =
      (if p && q then (-1 : ℂ) else 1) •
        symmetricLaws.fiberPure sectors tensorators B A ((symmetricLaws.fiberGrade sectors twistLaws
          B).component q (sectors.basic cylinders B e))
          ((symmetricLaws.fiberGrade sectors twistLaws A).component p (sectors.basic cylinders A d)) := by
  have hd : (symmetricLaws.fiberGrade sectors twistLaws A).Homogeneous r (sectors.basic cylinders A d) := by
    change (symmetricLaws.fiberGrade sectors twistLaws A).parity (sectors.basic cylinders A d) = _
    rw [symmetricLaws.fiberGrade_basic, hr]
    cases r <;> simp
  have he : (symmetricLaws.fiberGrade sectors twistLaws B).Homogeneous s (sectors.basic cylinders B e) := by
    change (symmetricLaws.fiberGrade sectors twistLaws B).parity (sectors.basic cylinders B e) = _
    rw [symmetricLaws.fiberGrade_basic, hs]
    cases s <;> simp
  rw [(symmetricLaws.fiberGrade sectors twistLaws A).component_of_homogeneous hd p,
    (symmetricLaws.fiberGrade sectors twistLaws B).component_of_homogeneous he q]
  by_cases hp : p = r <;> by_cases hq : q = s
  · subst p
    subst q
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsign : symmetricLaws.exchangeSign sectors twistLaws d.1 e.1 = if r && s then (-1 : ℂ) else 1 := by
      cases r <;> cases s <;> norm_num [exchangeSign, hr, hs]
    exact (symmetricLaws.fiberPure_swap_basic sectors tensorators unitorLaws twistLaws hT A B d e).trans
      (congrArg (· • symmetricLaws.fiberPure sectors tensorators B A (sectors.basic cylinders B e)
        (sectors.basic cylinders A d)) hsign)
  · simp only [hp, hq, ↓reduceIte, map_zero, zero_apply, smul_zero]
  · simp only [hp, hq, ↓reduceIte, map_zero, zero_apply, smul_zero]
  · simp only [hp, hq, ↓reduceIte, map_zero, smul_zero]

private theorem fiberPure_swap_basic_components (A B : Obj) (p q : Bool)
    (d : sectors.BasisTensorIndex cylinders A) (e : sectors.BasisTensorIndex cylinders B) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.swap A B)
        (symmetricLaws.fiberPure sectors tensorators A B ((symmetricLaws.fiberGrade sectors twistLaws
          A).component p (sectors.basic cylinders A d))
          ((symmetricLaws.fiberGrade sectors twistLaws B).component q (sectors.basic cylinders B e))) =
      (if p && q then (-1 : ℂ) else 1) •
        symmetricLaws.fiberPure sectors tensorators B A ((symmetricLaws.fiberGrade sectors twistLaws
          B).component q (sectors.basic cylinders B e))
          ((symmetricLaws.fiberGrade sectors twistLaws A).component p (sectors.basic cylinders A d)) := by
  rcases symmetricLaws.sign_cases twistLaws sectors d.1 with hd | hd <;>
    rcases symmetricLaws.sign_cases twistLaws sectors e.1 with he | he
  · exact symmetricLaws.fiberPure_swap_basic_of_sign sectors tensorators unitorLaws twistLaws hT A B p q d
      e false false hd he
  · exact symmetricLaws.fiberPure_swap_basic_of_sign sectors tensorators unitorLaws twistLaws hT A B p q d
      e false true hd he
  · exact symmetricLaws.fiberPure_swap_basic_of_sign sectors tensorators unitorLaws twistLaws hT A B p q d
      e true false hd he
  · exact symmetricLaws.fiberPure_swap_basic_of_sign sectors tensorators unitorLaws twistLaws hT A B p q d
      e true true hd he

/-- The exchange law after projecting each factor to an arbitrary parity. -/
theorem fiberPure_swap_components (A B : Obj) (p q : Bool)
    (x : sectors.extendedHilbert cylinders A) (y : sectors.extendedHilbert cylinders B) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.swap A B)
        (symmetricLaws.fiberPure sectors tensorators A B ((symmetricLaws.fiberGrade sectors twistLaws
          A).component p x)
          ((symmetricLaws.fiberGrade sectors twistLaws B).component q y)) =
      (if p && q then (-1 : ℂ) else 1) •
        symmetricLaws.fiberPure sectors tensorators B A ((symmetricLaws.fiberGrade sectors twistLaws
          B).component q y)
          ((symmetricLaws.fiberGrade sectors twistLaws A).component p x) := by
  let post := sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.swap A B)
  let ab := symmetricLaws.fiberPure sectors tensorators A B
  let ba := symmetricLaws.fiberPure sectors tensorators B A
  let ca := (symmetricLaws.fiberGrade sectors twistLaws A).component p
  let cb := (symmetricLaws.fiberGrade sectors twistLaws B).component q
  let ε : ℂ := if p && q then -1 else 1
  change post (ab (ca x) (cb y)) = ε • ba (cb y) (ca x)
  induction x using sectors.fiber_induction cylinders with
  | hclosed =>
    exact isClosed_eq
      (post.continuous.comp ((ab.flip (cb y)).continuous.comp ca.continuous))
      (((ba (cb y)).continuous.comp ca.continuous).const_smul ε)
  | hzero => simp only [map_zero, zero_apply, smul_zero]
  | hadd x z hx hz => simp only [map_add, add_apply, hx, hz, smul_add]
  | hsmul c x hx =>
    simp only [map_smul, smul_apply, hx]
    exact smul_comm _ _ _
  | hbasic d =>
    induction y using sectors.fiber_induction cylinders with
    | hclosed =>
      exact isClosed_eq
        (post.continuous.comp ((ab (ca (sectors.basic cylinders A d))).continuous.comp cb.continuous))
        (((ba.flip (ca (sectors.basic cylinders A d))).continuous.comp cb.continuous).const_smul ε)
    | hzero => simp only [map_zero, zero_apply, smul_zero]
    | hadd y z hy hz => simp only [map_add, add_apply, hy, hz, smul_add]
    | hsmul c y hy =>
      simp only [map_smul, smul_apply, hy]
      exact smul_comm _ _ _
    | hbasic e =>
      exact symmetricLaws.fiberPure_swap_basic_components sectors tensorators unitorLaws twistLaws
        hT A B p q d e

/-- Geometric exchange is the super-symmetry of the completed tensor product. -/
theorem fiberPure_swap (A B : Obj) (p q : Bool)
    (x : sectors.extendedHilbert cylinders A) (y : sectors.extendedHilbert cylinders B)
    (hx : (symmetricLaws.fiberGrade sectors twistLaws A).Homogeneous p x)
    (hy : (symmetricLaws.fiberGrade sectors twistLaws B).Homogeneous q y) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.swap A B)
      (symmetricLaws.fiberPure sectors tensorators A B x y) =
      (if p && q then (-1 : ℂ) else 1) • symmetricLaws.fiberPure sectors tensorators B A y x := by
  simpa only [(symmetricLaws.fiberGrade sectors twistLaws A).component_of_homogeneous hx p,
    (symmetricLaws.fiberGrade sectors twistLaws B).component_of_homogeneous hy q, ↓reduceIte] using
    symmetricLaws.fiberPure_swap_components sectors tensorators unitorLaws twistLaws hT A B p q x y

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
