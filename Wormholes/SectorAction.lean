module
public import Wormholes.FiniteTensoratorEquations

/-!
# The action of G on 𝒵(μ) in (9.13)

For a given x ∈ 𝒵(μ), a symmetry g with ‖g_μ x − x‖ ≥ ε exists
if and only if every finite set of the tests of (9.12) admits a solution
with the same lower bound. This is a compactness argument.
-/
@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

open EuclideanEvolution
variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)
  (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

/-- The underlying evolution comparison of an actual symmetry. -/
def intertwinerOfSymmetry (g : 𝒵.Aut) : 𝒵.evolution.UnitaryIntertwiner 𝒵.evolution where
  app := (𝒵.evolution.symmetrySystem 𝒵.gradedTensor.constraints).operator g
  preservesUnit := 𝒵.evolution.symmetry_fixes_one 𝒵.gradedTensor.constraints g
  natural _ _ f x := 𝒵.evolution.symmetry_intertwines_op 𝒵.gradedTensor.constraints g f x

/-- The component g_μ on the image of the projector representing μ. -/
def sectorAction (i : sectors.Index) : 𝒵.Aut →* (𝒵.sectorFiber sectors i ≃ₗᵢ[ℂ] 𝒵.sectorFiber sectors i) where
  toFun g := 𝒵.sectorUnitariesOf 𝒵 sectors (𝒵.intertwinerOfSymmetry g) i
  map_one' := LinearIsometryEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := LinearIsometryEquiv.ext fun _ => Subtype.ext rfl

theorem sectorAction_val (i : sectors.Index) (g : 𝒵.Aut) (x : 𝒵.sectorFiber sectors i) :
    (𝒵.sectorAction sectors i g x).val = 𝒵.action (sectors.rep i).obj g x.val := rfl

theorem continuous_sectorAction (i : sectors.Index) (x : 𝒵.sectorFiber sectors i) :
    Continuous (fun g => 𝒵.sectorAction sectors i g x) :=
  Continuous.subtype_mk ((𝒵.evolution.symmetrySystem 𝒵.gradedTensor.constraints).continuous_operator_apply _ _) _

/-- A tensor-compatible comparison is a full symmetry. Its parity
condition follows by taking a strong limit of Euclidean evolution operators. -/
def asSymmetry (u : 𝒵.evolution.UnitaryIntertwiner 𝒵.evolution)
    (ht : ∀ A B x y, u.app (disjointUnion.obj A B) (𝒵.gradedTensor.pure A B x y) =
      𝒵.gradedTensor.pure A B (u.app A x) (u.app B y)) : 𝒵.Aut :=
  ⟨u.app, (𝒵.gradedTensor.compatible_iff _).mpr ⟨u.preservesUnit, u.natural, 𝒵.comparison_even 𝒵 u, ht⟩⟩

theorem intertwinerOfSymmetry_tensor (g : 𝒵.Aut) (A B : Obj) (x : 𝒵.evolution.stateSpace A)
    (y : 𝒵.evolution.stateSpace B) :
    (𝒵.intertwinerOfSymmetry g).app (disjointUnion.obj A B) (𝒵.gradedTensor.pure A B x y) =
      𝒵.gradedTensor.pure A B ((𝒵.intertwinerOfSymmetry g).app A x) ((𝒵.intertwinerOfSymmetry g).app B y) :=
  𝒵.evolution.symmetry_preserves_tensor 𝒵.gradedTensor.constraints g (A,B) x y

/-- For every finite set of tests of (9.12), require a solution with
unit component the identity and ‖g_μ x − x‖ ≥ ε. -/
def ComponentDisplacement (i : sectors.Index) (x : 𝒵.sectorFiber sectors i) (ε : ℝ) : Prop :=
  𝒵.FiniteComponentEquations 𝒵 sectors (𝒵.intertwinerOfSymmetry 1) i (fun v => ε ≤ dist (v x) x)

theorem componentDisplacement_iff (i : sectors.Index) (x : 𝒵.sectorFiber sectors i) (ε : ℝ) :
    𝒵.ComponentDisplacement sectors i x ε ↔ ∃ g, ε ≤ dist (𝒵.sectorAction sectors i g x) x := by
  let v := 𝒵.intertwinerOfSymmetry 1
  have hc : IsClosed {g | ε ≤ dist (𝒵.sectorUnitariesOf 𝒵 sectors (v.translate g) i x) x} := by
    change IsClosed {g | ε ≤ dist ((v.translate g).app (sectors.rep i).obj x.val) x.val}
    exact isClosed_le continuous_const ((v.continuous_translate _ _).dist continuous_const)
  unfold ComponentDisplacement
  rw [𝒵.finiteComponentEquations_iff 𝒵 sectors v i _ hc]
  constructor
  · rintro ⟨u, hu, ht⟩
    exact ⟨𝒵.asSymmetry u ht, hu⟩
  · rintro ⟨g, hg⟩
    exact ⟨𝒵.intertwinerOfSymmetry g, hg, 𝒵.intertwinerOfSymmetry_tensor g⟩

end Realization
end Wormholes.TracePairingData
