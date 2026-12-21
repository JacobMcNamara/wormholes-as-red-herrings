module

public import HilbertSum.Nuclear
public import Wormholes.AntiunitaryAtEmpty
public import Wormholes.BUTFDPartition

/-!
# The ordinary trace of a bordism operator

For every self-bordism N : A → A the operator N̂ on ℋ̃_A is nuclear
with trace ζ(tr_Bord N). The twist is included as in (3.28).
First compute the trace for a composite by expanding the kets in
an orthonormal basis. Cutting off a short cylinder then gives the
result for any N.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.UnitaryBordism.Cylinders

open Spatial Spatial.Germ.Outward

universe y w u v i j
variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} {cylinders : unitaryBordisms.Cylinders}
    [TopologicalSpace unitaryBordisms.Closed]
  {ht : cylinders.Thermal} {partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection}
  (𝒵 : cylinders.Theory.{y} ht partitionFunction) {A : Boundary.{w} Component}
  {ι : Type*} (e : HilbertBasis ι ℂ (𝒵.evolution.stateSpace A))

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "v[" g "]" => 𝒵.evolution.op (ketBordism hermitianData A A g) 𝒵.evolution.one

set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 80000

/-- Every endomorphism acts by a Hilbert–Schmidt operator. -/
theorem op_norm_sq_hasSum (f : BordismIsoClass boundaryFunctor hermitianData A A) :
    HasSum (fun i => ‖𝒵.evolution.op f (e i)‖^2) (‖v[f]‖^2) :=
  HilbertPair.tfd_norm_sq (HilbertPair.ofUnitary (𝒵.tensor A (conjugateBoundary A)))
    (𝒯 𝒵 A) (𝒵.evolution.op f) e v[f] (fun x y => (𝒯_matrix_coeff 𝒵 f x y).symm)

theorem op_inner_hasSum (f g : BordismIsoClass boundaryFunctor hermitianData A A) :
    HasSum (fun i => inner ℂ (𝒵.evolution.op f (e i)) (𝒵.evolution.op g (e i)))
      (partitionFunction.ζ (unitaryBordisms.bordisms.bordismTrace (unitaryBordisms.bordisms.comp
        (unitaryBordisms.bordisms.dag f) g))) := by
  let P := HilbertPair.ofUnitary (𝒵.tensor A (conjugateBoundary A))
  have h := P.tfd_hasSum (𝒯 𝒵 A) (𝒵.evolution.op f) e v[f]
    (fun x y => (𝒯_matrix_coeff 𝒵 f x y).symm)
  have hs : HasSum (fun i => inner ℂ (P.pure (𝒵.evolution.op f (e i)) (𝒯 𝒵 A (e i))) v[g])
      (inner ℂ v[f] v[g]) := by
    unfold HasSum at *
    exact (Filter.Tendsto.inner (𝕜 := ℂ) h (tendsto_const_nhds (x := v[g]))).congr
      fun _ => sum_inner _ _ _
  have hg : inner ℂ v[f] v[g] =
      partitionFunction.ζ (unitaryBordisms.bordisms.bordismTrace (unitaryBordisms.bordisms.comp
        (unitaryBordisms.bordisms.dag f) g)) :=
    TracePairingData.EuclideanEvolution.ketBordism_gram
      (cylinders.ketBordisms ht (unitaryBordisms.bordismGluing.conjugation cylinders.toCylinders
        cylinders.stable)) 𝒵.evolution f g
  rw [← hg]
  exact hs.congr_fun fun i => 𝒯_matrix_coeff 𝒵 g (e i) (𝒵.evolution.op f (e i))

/-- The trace is the unconditional sum of the diagonal in any
orthonormal basis, including for a non-self-adjoint endomorphism. -/
theorem op_trace_hasSum (f : BordismIsoClass boundaryFunctor hermitianData A A) :
    HasSum (fun i => inner ℂ (e i) (𝒵.evolution.op f (e i)))
      (partitionFunction.ζ (unitaryBordisms.bordisms.bordismTrace f)) := by
  obtain ⟨s,hs,g,rfl⟩ := cylinders.cut f
  let c := cylinders.atTime A s hs
  have h := op_inner_hasSum 𝒵 e c g
  unfold c at h
  rw [cylinders.reflect] at h
  refine h.congr_fun fun i => ?_
  have he : 𝒵.evolution.op (unitaryBordisms.bordisms.dag (cylinders.atTime A s hs)) =
      (𝒵.evolution.op (cylinders.atTime A s hs)).adjoint := 𝒵.evolution.adjoint _
  rw [cylinders.reflect] at he
  erw [𝒵.evolution.comp, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    ← he]

/-- tr(N̂) = ζ(tr_Bord N) without any assumption of positivity
or self-adjointness on N̂. -/
theorem op_nuclear_trace (f : BordismIsoClass boundaryFunctor hermitianData A A) :
    ∃ h : 𝒵.evolution.op f ∈ TauCeti.nuclearOperators ℂ (𝒵.evolution.stateSpace A) (𝒵.evolution.stateSpace A),
      HilbertSum.nuclearTrace h = partitionFunction.ζ (unitaryBordisms.bordisms.bordismTrace f) := by
  obtain ⟨s,hs,g,rfl⟩ := cylinders.cut f
  obtain ⟨I,b₀,_⟩ := exists_hilbertBasis ℂ (𝒵.evolution.stateSpace A)
  let c := cylinders.atTime A s hs
  let d := unitaryBordisms.bordisms.dag g
  have he : 𝒵.evolution.op (unitaryBordisms.bordisms.comp c g) =
    (𝒵.evolution.op c).comp (𝒵.evolution.op d).adjoint := by
    have hdag : 𝒵.evolution.op d = (𝒵.evolution.op g).adjoint := 𝒵.evolution.adjoint g
    rw [hdag, ContinuousLinearMap.adjoint_adjoint]
    exact 𝒵.evolution.comp c g
  obtain ⟨hn,htr⟩ := HilbertSum.trace_of_comp_adjoint b₀ (𝒵.evolution.op d) (𝒵.evolution.op c)
    (op_norm_sq_hasSum 𝒵 b₀ d).summable (op_norm_sq_hasSum 𝒵 b₀ c).summable he
  have hg := op_inner_hasSum 𝒵 b₀ d c
  unfold d at hg
  rw [unitaryBordisms.bordisms.invol, unitaryBordisms.bordisms.cyclic] at hg
  exact ⟨hn,htr.unique hg⟩

/-- Any bordism operator is trace class, also between distinct boundaries.
It factors through a positive cylinder on the outgoing boundary. -/
theorem op_nuclear {B : Boundary.{w} Component} (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    𝒵.evolution.op f ∈ TauCeti.nuclearOperators ℂ (𝒵.evolution.stateSpace A) (𝒵.evolution.stateSpace B) := by
  obtain ⟨s,hs,g,rfl⟩ := cylinders.cut f
  obtain ⟨hn,_⟩ := op_nuclear_trace 𝒵 (cylinders.atTime B s hs)
  erw [𝒵.evolution.comp]
  exact TauCeti.comp_right_mem_nuclearOperators hn _

theorem op_trace (f : BordismIsoClass boundaryFunctor hermitianData A A) :
    HilbertSum.nuclearTrace (op_nuclear 𝒵 f) = partitionFunction.ζ (unitaryBordisms.bordisms.bordismTrace f) :=
  (op_nuclear_trace 𝒵 f).choose_spec

/-- Untwisted gluing computes the super-trace. It inserts the parity
operator in the Hilbert trace, even for a nonhomogeneous basis. -/
theorem op_supertrace (f : BordismIsoClass boundaryFunctor hermitianData A A) :
    HasSum (fun i => inner ℂ (e i) ((𝒵.grade A).parity (𝒵.evolution.op f (e i))))
      (partitionFunction.ζ (unitaryBordisms.bordismGluing.str f)) := by
  let u := Boundary.twist hermitianData.twistIso A
  have he : unitaryBordisms.bordisms.bordismTrace (relabelOutgoing hermitianData u f) =
    unitaryBordisms.bordismGluing.str f := by
    change unitaryBordisms.bordismGluing.str (relabelOutgoing hermitianData u (relabelOutgoing hermitianData
      u f)) = unitaryBordisms.bordismGluing.str f
    have hu : u ≫ u = 𝟙 A := (hermitianData.family_laws unitaryBordisms.hermitianLaws).square A
    rw [outgoing_comp, hu, outgoing_id]
  rw [← he]
  refine (op_trace_hasSum 𝒵 e (relabelOutgoing hermitianData u f)).congr_fun fun i => ?_
  have hp : 𝒵.evolution.op (relabelOutgoing hermitianData u f) (e i) = 𝒵.map u (𝒵.evolution.op f (e i)) :=
    𝒵.post u f _
  rw [hp, (canonical 𝒵).spin_statistics]

end Wormholes.UnitaryBordism.Cylinders
