module

public import Wormholes.PinPlusSpinBundle

/-!
# Extension of the Pin⁺ bundle to the stabilized spin bundle

Apply the stabilized Clifford homomorphism in every fiber. Chart changes
intertwine these homomorphisms. The embedding of groups then gives an
embedding of total spaces by comparing neighborhoods in matching charts.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinAtlas

open CliffordAlgebra Topology Filter

private theorem inducing_of_charts {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] (f : X → Y) (g : X' → Y')
    (hg : IsInducing g) (x : X) (e : OpenPartialHomeomorph X X') (d : OpenPartialHomeomorph Y Y')
    (hx : x ∈ e.source) (hs : f ⁻¹' d.source = e.source) (hc : d ∘ f = g ∘ e) :
    𝓝 x = comap f (𝓝 (f x)) := by
  have hy : f x ∈ d.source := show x ∈ f ⁻¹' d.source from hs.symm ▸ hx
  have hy' : d (f x) = g (e x) := congrFun hc x
  rw [e.nhds_eq_comap_inf_principal hx, d.nhds_eq_comap_inf_principal hy, comap_inf,
    comap_principal, hs, comap_comap, hc, hy', ← comap_comap, ← hg.nhds_eq_comap]

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (unitVector : L) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

local notation "spinAtlas" => pinAtlas.toSpin unitVector hd hL
local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "spinCore" => SpinAtlas.spinCore (pinAtlas.toSpin unitVector hd hL) ho base hb
local notation "ψ" => pinToSpin V unitVector hd

/-- The canonical map of total spaces induced by the stabilized lift. -/
def spinMap : (pinCore).TotalSpace → (spinCore).TotalSpace :=
  pinAtlas.lifts.bundleMap (spinAtlas).lifts ho base hb pinAtlas.continuous (spinAtlas).continuous ψ

local notation "Φ" => pinAtlas.spinMap ho base hb unitVector hd hL

theorem spinMap_proj (p : (pinCore).TotalSpace) : (spinCore).proj (Φ p) = (pinCore).proj p := rfl

theorem spinMap_act (p : (pinCore).TotalSpace) (g : pinPlus V) :
    Φ (pinAtlas.lifts.act ho base hb pinAtlas.continuous p g) =
      (spinAtlas).lifts.act ho base hb (spinAtlas).continuous (Φ p) (ψ g) :=
  pinAtlas.lifts.bundleMap_act (spinAtlas).lifts ho base hb pinAtlas.continuous (spinAtlas).continuous ψ p g

theorem localTriv_spinMap (i : ChartIndex) (p : (pinCore).TotalSpace) :
    (spinCore).localTriv i (Φ p) = Prod.map id ψ ((pinCore).localTriv i p) :=
  pinAtlas.lifts.localTriv_bundleMap (spinAtlas).lifts ho base hb pinAtlas.continuous (spinAtlas).continuous
    ψ rfl i p

theorem spinMap_continuous : Continuous (Φ) :=
  pinAtlas.lifts.continuous_bundleMap (spinAtlas).lifts ho base hb pinAtlas.continuous (spinAtlas).continuous
    ψ rfl
    (pinToSpin_continuous unitVector hd)

theorem spinMap_injective : Function.Injective (Φ) := by
  rintro ⟨x, u⟩ ⟨y, v⟩ h
  have hxy : x = y := congrArg (spinCore).proj h
  subst y
  have hu : ψ u = ψ v := congrArg (fun p : (spinCore).TotalSpace =>
    (show spinGroup (form (Stabilized V L)) from p.snd)) h
  exact congrArg (fun w : pinPlus V => (⟨x, w⟩ : (pinCore).TotalSpace)) (pinToSpin_injective unitVector hd hu)

theorem spinMap_isEmbedding [Nontrivial V] : IsEmbedding (Φ) := by
  have hψ : IsEmbedding (ψ) :=
    ((pinToSpin_continuous unitVector hd).isClosedEmbedding (pinToSpin_injective unitVector hd)).isEmbedding
  refine ⟨isInducing_iff_nhds.mpr (fun p => ?_), pinAtlas.spinMap_injective ho base hb unitVector hd hL⟩
  let i := base p.proj
  exact inducing_of_charts (Φ) (Prod.map id ψ) (IsEmbedding.id.prodMap hψ).isInducing p
    ((pinCore).localTriv i).toOpenPartialHomeomorph ((spinCore).localTriv i).toOpenPartialHomeomorph
    (hb p.proj) rfl (funext (pinAtlas.localTriv_spinMap ho base hb unitVector hd hL i))

end Wormholes.PinPlus.PinAtlas
