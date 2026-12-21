module
public import Wormholes.RegularAction
public import Wormholes.DaggerProduct
public import Wormholes.KernelContinuity
public import Wormholes.CylinderLimit

/-!
# Cylinders as approximate identities (Appendix B)

Use the cylinders C_B(β) of (3.22) and the ordinary trace (3.28).
The overlap of the two cylinder states at s,t > 0 is
ζ(tr_Bord C_B(s+t)). Continuity of the closed 𝓧-manifold up to
isomorphism, followed by Axiom 4.4, gives norm continuity of |C_B(β)⟩
for β > 0.

For the strong limit at zero, cut a short cylinder off an individual
bordism as in Proposition B.9. The parameter can depend on the bordism.
The analytic estimate extends the limit to every vector on both
sides of (7.1). No norm limit of the cylinder states at zero is
required.
-/
@[expose] public noncomputable section
open Filter Set
open scoped Topology
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C : Obj}

/-- Properties of the cylinders used here. `thermal` concerns
tr_Bord C_B(β) as a closed manifold. `cut` concerns the outgoing
boundary. In the geometric proof both are theorems. Values of
`cyl` at β ≤ 0 play no role in any of the laws. -/
structure CylinderSemigroup (bordisms : TracePairingData reflection) where
  cyl : ∀ B, ℝ → bordisms.Hom B B
  add : ∀ B s t, 0 < s → 0 < t → cyl B (s + t) = bordisms.comp (cyl B s) (cyl B t)
  self : ∀ B t, 0 < t → bordisms.dag (cyl B t) = cyl B t
  thermal : ∀ B, ContinuousOn (fun t => bordisms.bordismTrace (cyl B t)) (Ioi (0 : ℝ))
  cut : ∀ {A B} (f : bordisms.Hom A B), ∃ s : ℝ, 0 < s ∧
    ∃ g : bordisms.Hom A B, bordisms.comp (cyl B s) g = f

variable (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
  bordisms.CylinderSemigroup)

theorem cylinder_overlap (B : Obj) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (bordisms.homKernel partitionFunction B B).value (cylinders.cyl B s) (cylinders.cyl B t) =
      partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl B (s+t))) := by
  rw [bordisms.homKernel_value, tracePairing, cylinders.self B s hs, cylinders.add B s t hs ht]

theorem continuous_cylinder_ket (B : Obj) :
    ContinuousOn (fun t => bordisms.ket partitionFunction (cylinders.cyl B t)) (Ioi (0 : ℝ)) := by
  intro t ht
  have ht' : 0 < t := ht
  have hthermal : ContinuousAt (fun s => partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl B s)))
    (t+t) :=
    partitionFunction.continuous_ζ.continuousAt.comp
      ((cylinders.thermal B).continuousAt (Ioi_mem_nhds (add_pos ht' ht')))
  have hid : Tendsto (fun s => s) (𝓝[Ioi 0] t) (𝓝 t) := nhdsWithin_le_nhds
  apply (bordisms.homKernel partitionFunction B B).tendsto_ket_of_overlap_tendsto
  · rw [cylinder_overlap partitionFunction cylinders B ht' ht']
    apply (hthermal.tendsto.comp (hid.add hid)).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (cylinder_overlap partitionFunction cylinders B hs hs).symm
  · rw [cylinder_overlap partitionFunction cylinders B ht' ht']
    apply (hthermal.tendsto.comp (hid.add tendsto_const_nhds)).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (cylinder_overlap partitionFunction cylinders B hs ht').symm

theorem left_cylinder_continuous (A B : Obj) :
    ContinuousOn (fun t => left partitionFunction traceFolds A (cylinders.cyl B t)) (Ioi (0 : ℝ)) :=
  (compose partitionFunction traceFolds A B B).continuous.comp_continuousOn (continuous_cylinder_ket
    partitionFunction cylinders B)

theorem left_cylinder_strong (A B : Obj) (x : bordisms.HSHom partitionFunction A B) :
    Tendsto (fun t => left partitionFunction traceFolds A (cylinders.cyl B t) x) (𝓝[>] 0) (𝓝 x) := by
  apply cylinder_strong_tendsto_of_collars (fun t => left partitionFunction traceFolds A (cylinders.cyl B t))
    _ _ (left_cylinder_continuous partitionFunction traceFolds cylinders A B)
      (bordisms.homKernel partitionFunction A B).ket
    (bordisms.homKernel partitionFunction A B).dense_span_ket _ x
  · intro s t hs ht
    rw [cylinders.add B s t hs ht, left_comp]
    rfl
  · intro t ht
    change (left partitionFunction traceFolds A (cylinders.cyl B t)).adjoint =
      left partitionFunction traceFolds A (cylinders.cyl B t)
    rw [left_adjoint, cylinders.self B t ht]
  · intro f
    obtain ⟨s, hs, g, rfl⟩ := cylinders.cut f
    exact ⟨s, hs, bordisms.ket partitionFunction g, left_ket partitionFunction traceFolds _ _⟩

theorem right_cylinder_strong (A B : Obj) (x : bordisms.HSHom partitionFunction A B) :
    Tendsto (fun t => right partitionFunction traceFolds B (cylinders.cyl A t) x) (𝓝[>] 0) (𝓝 x) := by
  have h := (bordisms.dagger partitionFunction (A := B) (B := A)).continuous.continuousAt.tendsto.comp
    (left_cylinder_strong partitionFunction traceFolds cylinders B A (bordisms.dagger partitionFunction x))
  rw [bordisms.dagger_invol] at h
  apply h.congr'
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp] with t ht
  change bordisms.dagger partitionFunction (compose partitionFunction traceFolds B A A (bordisms.ket
    partitionFunction (cylinders.cyl A t)) (bordisms.dagger partitionFunction x)) =
    compose partitionFunction traceFolds A A B x (bordisms.ket partitionFunction (cylinders.cyl A t))
  rw [dagger_compose, bordisms.dagger_invol, bordisms.dagger_ket, cylinders.self A t ht]

include cylinders in
/-- Already the summand based at the source separates completed left multipliers. -/
theorem left_faithful : Function.Injective (compose partitionFunction traceFolds A A B) := by
  intro f g he
  apply tendsto_nhds_unique (right_cylinder_strong partitionFunction traceFolds cylinders A B f)
  have H := right_cylinder_strong partitionFunction traceFolds cylinders A B g
  apply H.congr'
  exact Eventually.of_forall fun t =>
    congrArg (fun T : bordisms.HSHom partitionFunction A A →L[ℂ] bordisms.HSHom partitionFunction A B =>
      T (bordisms.ket partitionFunction (cylinders.cyl A t))) he.symm

include cylinders in
theorem right_faithful : Function.Injective (compose partitionFunction traceFolds A B B).flip := by
  intro f g he
  apply tendsto_nhds_unique (left_cylinder_strong partitionFunction traceFolds cylinders A B f)
  have H := left_cylinder_strong partitionFunction traceFolds cylinders A B g
  apply H.congr'
  exact Eventually.of_forall fun t =>
    congrArg (fun T : bordisms.HSHom partitionFunction B B →L[ℂ] bordisms.HSHom partitionFunction A B =>
      T (bordisms.ket partitionFunction (cylinders.cyl B t))) he.symm

end Wormholes.TracePairingData
