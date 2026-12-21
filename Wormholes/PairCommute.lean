module

public import Wormholes.PairCoordinates

/-!
# Commutation of coordinate state operations

Adjointness makes each operation homogeneous after pairing, even when no
homogeneity of the state-valued operation is assumed. Kernel commutation
therefore survives conjugate rescaling and passes to formal real states.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {E : κ → Type*} [∀ a, Fintype (E a)] {y : ∀ a, (Y a).HSProjector}
  {diagrams : MorphismDiagrams Y E y} {cylinders : bordisms.CylinderSemigroup}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {hi : sectors.IntegralSectorDimensions cylinders}
  {O : ProjectorImage bordisms partitionFunction traceFolds}

private theorem kernelOfHom_star_resolution (T : ∀ a, sectors.Resolution (Y a))
    (To : sectors.Resolution O) (p q : diagrams.KernelIndex O) :
    star (diagrams.kernelOfHom cylinders hi T p q) = diagrams.kernelOfHom cylinders hi T q p := by
  rw [← diagrams.testOf_kernel cylinders hi T To p q, ← diagrams.testOf_kernel cylinders hi T To q p]
  exact (diagrams.matrix cylinders hi T).kernel_star _ _

namespace AdjointPair

variable (A B : diagrams.AdjointPair cylinders hi O O)
  (T : ∀ a, sectors.Resolution (Y a)) (To : sectors.Resolution O)

include To

/-- Both branches are adjoint to the opposite branch under the state kernel. -/
theorem act_adjoint (i : Bool) (p q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders hi T (A.act i p) q =
      diagrams.kernelOfHom cylinders hi T p (A.act (!i) q) := by
  cases i with
  | false => exact A.adjoint T p q
  | true =>
    have h := congrArg star (A.adjoint T q p)
    rw [kernelOfHom_star_resolution T To, kernelOfHom_star_resolution T To] at h
    exact h.symm

/-- Scalars in the input amplitude pass through either operation after
pairing, by adjointness alone. -/
theorem act_scale_pairing (i : Bool) (p q : diagrams.KernelIndex O) (c : ℂ) :
    diagrams.kernelOfHom cylinders hi T (A.act i (p.scale c)) q =
      c * diagrams.kernelOfHom cylinders hi T (A.act i p) q := by
  rw [A.act_adjoint T To, diagrams.kernelOfHom_scale_left, A.act_adjoint T To]

omit To in
@[simp] theorem scale_act (c : ℂ) (i : Bool) (p : diagrams.KernelIndex O) :
    (A.scale c).act i p = (A.act i p).scale (if i then star c else c) := by
  cases i <;> rfl

/-- Kernel commutation is preserved by conjugate scaling of both pairs. -/
theorem scale_kernel_commute
    (hc : ∀ i j : Bool, ∀ p q : diagrams.KernelIndex O,
      diagrams.kernelOfHom cylinders hi T (A.act i (B.act j p)) q =
        diagrams.kernelOfHom cylinders hi T (B.act j (A.act i p)) q)
    (c d : ℂ) (i j : Bool) (p q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders hi T ((A.scale c).act i ((B.scale d).act j p)) q =
      diagrams.kernelOfHom cylinders hi T ((B.scale d).act j ((A.scale c).act i p)) q := by
  simp only [scale_act, diagrams.kernelOfHom_scale_left,
    A.act_scale_pairing T To, B.act_scale_pairing T To, hc i j]
  ring

/-- Real and imaginary coordinate pairs inherit kernel commutation. -/
theorem coordinate_kernel_commute
    (hc : ∀ i j : Bool, ∀ p q : diagrams.KernelIndex O,
      diagrams.kernelOfHom cylinders hi T (A.act i (B.act j p)) q =
        diagrams.kernelOfHom cylinders hi T (B.act j (A.act i p)) q)
    (x y : Bool) (i j : Bool) (p q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders hi T ((A.coordinate x).act i ((B.coordinate y).act j p)) q =
      diagrams.kernelOfHom cylinders hi T ((B.coordinate y).act j ((A.coordinate x).act i p)) q :=
  A.scale_kernel_commute B T To hc _ _ i j p q

/-- Kernel commutation of branches gives commutation of their real linear sums. -/
theorem stateOp_commute
    (hc : ∀ i j : Bool, ∀ p q : diagrams.KernelIndex O,
      diagrams.kernelOfHom cylinders hi T (A.act i (B.act j p)) q =
        diagrams.kernelOfHom cylinders hi T (B.act j (A.act i p)) q)
    (p q : diagrams.KernelIndex O →₀ ℝ) :
    (diagrams.matrix cylinders hi T).statePairing (diagrams.testOf cylinders T To)
        (MatrixDiagrams.stateOp A.act (MatrixDiagrams.stateOp B.act p)) q =
      (diagrams.matrix cylinders hi T).statePairing (diagrams.testOf cylinders T To)
        (MatrixDiagrams.stateOp B.act (MatrixDiagrams.stateOp A.act p)) q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | single a r =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single b s =>
      have hr : Finsupp.single a r = r • Finsupp.single a 1 := by simp
      have hs : Finsupp.single b s = s • Finsupp.single b 1 := by simp
      rw [hr, hs]
      simp only [map_smul, LinearMap.smul_apply, MatrixDiagrams.stateOp_single,
        map_add, LinearMap.add_apply, MatrixDiagrams.statePairing_single,
        diagrams.testOf_kernel, hc]
      ring

/-- Coordinate operators commute under the pulled-back real pairing. -/
theorem coordinate_stateOp_commute
    (hc : ∀ i j : Bool, ∀ p q : diagrams.KernelIndex O,
      diagrams.kernelOfHom cylinders hi T (A.act i (B.act j p)) q =
        diagrams.kernelOfHom cylinders hi T (B.act j (A.act i p)) q)
    (x y : Bool) (p q : diagrams.KernelIndex O →₀ ℝ) :
    (diagrams.matrix cylinders hi T).statePairing (diagrams.testOf cylinders T To)
        (MatrixDiagrams.stateOp (A.coordinate x).act
          (MatrixDiagrams.stateOp (B.coordinate y).act p)) q =
      (diagrams.matrix cylinders hi T).statePairing (diagrams.testOf cylinders T To)
        (MatrixDiagrams.stateOp (B.coordinate y).act
          (MatrixDiagrams.stateOp (A.coordinate x).act p)) q :=
  (A.coordinate x).stateOp_commute (B.coordinate y) T To
    (A.coordinate_kernel_commute B T To hc x y) p q

/-- It suffices to check the forward branch of the first pair against both
branches of the second pair. -/
theorem kernel_commute_of_forward
    (hc : ∀ j : Bool, ∀ p q : diagrams.KernelIndex O,
      diagrams.kernelOfHom cylinders hi T (A.act false (B.act j p)) q =
        diagrams.kernelOfHom cylinders hi T (B.act j (A.act false p)) q)
    (i j : Bool) (p q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders hi T (A.act i (B.act j p)) q =
      diagrams.kernelOfHom cylinders hi T (B.act j (A.act i p)) q := by
  cases i with
  | false => exact hc j p q
  | true =>
    have h := congrArg star (hc (!j) q p)
    rw [kernelOfHom_star_resolution T To, kernelOfHom_star_resolution T To] at h
    simp only [A.act_adjoint T To, B.act_adjoint T To, Bool.not_true]
    exact h.symm

end AdjointPair
end Wormholes.TracePairingData.MorphismDiagrams
