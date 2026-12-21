module

public import Wormholes.PinPlusBundleMap
public import Mathlib.Topology.Covering.Quotient

/-!
# A discrete kernel gives a covering of the two total spaces

Pull disjoint neighborhoods back in one bundle chart. This works
without global compactness or separation hypotheses on the base.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

open Set Topology

variable {ι M G K : Type*} [Group G] [Group K] [TopologicalSpace M]
  [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalGroup G] [ContinuousMul K]
  {U : ι → Set M} (cocycle₁ : Cocycle U G) (cocycle₂ : Cocycle U K) (ho : ∀ i, IsOpen (U i))
  (base : M → ι) (hb : ∀ x, x ∈ U (base x))
  (ha : ∀ i j, ContinuousOn (cocycle₁.transition i j) (U i ∩ U j))
  (hb' : ∀ i j, ContinuousOn (cocycle₂.transition i j) (U i ∩ U j))
  (f : G →* K)

local notation "bundleCore₁" => cocycle₁.core ho base hb ha
local notation "bundleCore₂" => cocycle₂.core ho base hb hb'

local notation "bundleMap" => cocycle₁.bundleMap cocycle₂ ho base hb ha hb' f
local notation "R" => cocycle₁.act ho base hb ha

@[instance_reducible] def kernelAction : MulAction f.ker.op (bundleCore₁).TotalSpace where
  smul g p := R p g.val.unop
  one_smul p := cocycle₁.act_one ho base hb ha p
  mul_smul g h p := (cocycle₁.act_mul ho base hb ha p h.val.unop g.val.unop).symm

theorem bundleMap_covering (he : cocycle₁.map f = cocycle₂) (hf : IsCoveringMap f)
    (hs : Function.Surjective f) (hker : IsDiscrete (f.ker : Set G)) : IsCoveringMap (bundleMap) := by
  let := cocycle₁.kernelAction ho base hb ha f
  have hc := cocycle₁.continuous_bundleMap cocycle₂ ho base hb ha hb' f he hf.continuous
  have hq := (cocycle₁.isOpenMap_bundleMap cocycle₂ ho base hb ha hb' f he hf.isOpenMap).isQuotientMap
    hc (cocycle₁.surjective_bundleMap cocycle₂ ho base hb ha hb' f hs)
  have hfq := (hf.isQuotientMap hs).isQuotientCoveringMap_of_subgroupOp f.ker hker
    (by intro x y; rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one])
  apply IsQuotientCoveringMap.isCoveringMap (G := f.ker.op)
  refine
    { toIsQuotientMap := hq
      continuous_const_smul := ?_
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro g
    exact (cocycle₁.continuous_act ho base hb ha).comp
      (continuous_id.prodMk (continuous_const (y := g.val.unop)))
  · intro p q
    constructor
    · intro e
      have heq : (bundleCore₁).proj q = (bundleCore₁).proj p := congrArg (bundleCore₂).proj e.symm
      obtain ⟨g, rfl, _⟩ := cocycle₁.existsUnique_act ho base hb ha q p heq
      rw [bundleMap_act] at e
      have hg : f g = 1 :=
        (cocycle₂.existsUnique_act ho base hb hb' (bundleMap q) (bundleMap q) rfl).unique e
          (cocycle₂.act_one ho base hb hb' _)
      exact ⟨⟨MulOpposite.op g, hg⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      change bundleMap (R q g.val.unop) = bundleMap q
      have hg : f g.val.unop = 1 := g.property
      rw [bundleMap_act, hg, act_one]
  · intro p
    let chart := fun q : (bundleCore₁).TotalSpace => ((bundleCore₁).localTriv (base p.proj) q).2
    have hchart : ContinuousAt chart p :=
      ((FiberBundle.continuousAt_totalSpace G (id : (bundleCore₁).TotalSpace → (bundleCore₁).TotalSpace)
        (x₀ := p)).mp continuousAt_id).2
    obtain ⟨W, hW, hd⟩ := hfq.disjoint (chart p)
    refine ⟨chart ⁻¹' W, hchart.preimage_mem_nhds hW, ?_⟩
    rintro g ⟨_, ⟨q, hq', rfl⟩, hq''⟩
    apply hd g
    refine ⟨chart (R q g.val.unop), ⟨chart q, hq', ?_⟩, hq''⟩
    change chart q * g.val.unop = _
    exact (congrArg Prod.snd (cocycle₁.localTriv_act ho base hb ha (base p.proj) q g.val.unop)).symm

end Wormholes.PinPlus.Cocycle
