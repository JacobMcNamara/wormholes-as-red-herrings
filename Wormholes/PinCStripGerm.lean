module

public import Wormholes.PinCStripBundle

/-!
# Ambient germs of changes between strips with time-dependent coframes

The bundle map is an open embedding when the spatial map is a
homeomorphism. Its image is exactly the smaller time interval.
After transport to cylinder coordinates its germ keeps time unchanged
and acts on the second factor by the restricted bundle isomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Wormholes.Spatial.Germ Wormholes.Spatial.Germ.Cylinder
open Set Filter

variable {V M VectorSpace ChartIndex M' E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b b' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b'}
    {h : b ≤ b'} {f : M → M'}
  (d : StripMap coframes coframes' h f)
  (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ y, y ∈ U' (base' y)) (hf : IsHomeomorph f)

local notation "collarCore" => coframes.core base hb
local notation "T'" => coframes'.core base' hb'
local notation "Ψ" => coframes.product base hb
local notation "Ψ'" => coframes'.product base' hb'
local notation "onTimeStrip" => d.onStrip base hb base' hb'
local notation "sliceEquiv" => d.sliceEquiv base hb base' hb' hf

/-- Express the strip map as an open partial homeomorphism in the original
bundle coordinates, using the time inclusion and the map at time zero. -/
def stripChart : OpenPartialHomeomorph (collarCore).TotalSpace (T').TotalSpace :=
  ((Ψ).transOpenPartialHomeomorph
    ((widenChart h coframes.width).prod (sliceEquiv).toOpenPartialHomeomorph)).transHomeomorph (Ψ').symm

local notation "stripChart" => d.stripChart base hb base' hb' hf

theorem stripChart_apply (p : (collarCore).TotalSpace) : stripChart p = onTimeStrip p := by
  apply (Ψ').injective
  rw [onStrip_product]
  exact (Ψ').apply_symm_apply _

theorem stripChart_source : (stripChart).source = univ :=
  eq_univ_of_forall fun _ => ⟨mem_univ _,mem_univ _⟩

theorem stripChart_target : (stripChart).target = {p | p.proj.1.val ∈ Ioo (-b) b} := by
  ext p
  exact ⟨fun hp => hp.1,fun hp => ⟨hp,mem_univ _⟩⟩

theorem stripChart_zeroSlice (q : (T').TotalSpace) (hq : q ∈ coframes'.zeroSlice base' hb') :
    q ∈ (stripChart).target := by
  rw [stripChart_target]
  change q.proj.1.val = 0 at hq
  change q.proj.1.val ∈ Ioo (-b) b
  rw [hq]
  exact (zeroTime coframes.width).property

def germMap : Map (coframes.zeroSlice base hb) (coframes'.zeroSlice base' hb') where
  partialHomeomorph := stripChart
  source := by rw [stripChart_source]; exact subset_univ _
  target := fun q hq => d.stripChart_zeroSlice base hb base' hb' hf q hq
  maps p hp := by
    rw [stripChart_apply]
    exact hp
  back q hq := by
    have he := (stripChart).right_inv (d.stripChart_zeroSlice base hb base' hb' hf q hq)
    rw [stripChart_apply] at he
    exact (show onTimeStrip ((stripChart).symm q) ∈ coframes'.zeroSlice base' hb' from he.symm ▸ hq)

theorem germMap_apply (p : (collarCore).TotalSpace) :
    (d.germMap base hb base' hb' hf).partialHomeomorph p = onTimeStrip p :=
  d.stripChart_apply base hb base' hb' hf p

def germ : Arrow (coframes.zeroSlice base hb) (coframes'.zeroSlice base' hb') :=
  Arrow.mk (d.germMap base hb base' hb' hf)

/-- In the two cylinder charts the induced germ is vertical. -/
theorem germ_vertical :
    (d.germ base hb base' hb' hf).trans (coframes'.germ base' hb') =
      (coframes.germ base hb).trans (Cylinder.vertical (sliceEquiv)) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  apply Eventually.of_forall
  intro p
  change ((stripChart p).proj.1.val, (Ψ' (stripChart p)).2) =
      (p.proj.1.val, sliceEquiv (Ψ p).2)
  rw [stripChart_apply, onStrip_product]
  rfl

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
