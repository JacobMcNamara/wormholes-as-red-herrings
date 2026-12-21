module

public import Wormholes.SmoothArcTransport
public import Wormholes.SmoothArcComponent

/-! # Sections and specified lifts of embedded arcs -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]

/-- A continuous section of a map over a specified subspace. -/
def HasSection (π : E → M) (S : Set M) : Prop :=
  ∃ f : C(S, E), ∀ x, π (f x) = x.val

variable [MulAction ℤˣ E] {π : E → M} (hp : IsQuotientCoveringMap π ℤˣ)

/-- A section supplies a closed lift for any path in its domain. -/
theorem transportSign_section {S : Set M} (f : C(S, E))
    (hf : ∀ x, π (f x) = x.val) {x y : M} (γ : Path x y)
    (hγ : Set.range γ ⊆ S) (hx : x ∈ S) (hy : y ∈ S) :
    transportSign hp γ ⟨f ⟨x, hx⟩, hf _⟩ ⟨f ⟨y, hy⟩, hf _⟩ = 1 := by
  let Γ : C(unitInterval, E) :=
    f.comp ⟨fun t => ⟨γ t, hγ ⟨t, rfl⟩⟩, γ.continuous.subtype_mk _⟩
  apply transportSign_of_lift hp γ _ _ 1 Γ
  · exact funext fun t => hf ⟨γ t, hγ ⟨t, rfl⟩⟩
  · change f ⟨γ 0, _⟩ = f ⟨x, hx⟩
    congr 1
    exact Subtype.ext γ.source
  · change f ⟨γ 1, _⟩ = 1 • f ⟨y, hy⟩
    rw [one_smul]
    congr 1
    exact Subtype.ext γ.target

namespace ChartArc

/-- A lift of the entire arc parameter interval, with a prescribed lift at the left endpoint. -/
def parameterLift (a : ChartArc M) (s : π ⁻¹' {a.left}) : C(Icc a.lo a.hi, E) := by
  let : ContractibleSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).contractibleSpace ⟨a.lo, le_rfl, a.lt.le⟩
  let : LocallyPathConnectedSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).locallyPathConnectedSpace
  exact (hp.isCoveringMap.existsUnique_continuousMap_lifts a.path
    ⟨a.lo, le_rfl, a.lt.le⟩ s.val s.property).choose

theorem parameterLift_spec (a : ChartArc M) (s : π ⁻¹' {a.left}) :
    a.parameterLift hp s ⟨a.lo, le_rfl, a.lt.le⟩ = s.val ∧
      π ∘ a.parameterLift hp s = a.path := by
  let : ContractibleSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).contractibleSpace ⟨a.lo, le_rfl, a.lt.le⟩
  let : LocallyPathConnectedSpace (Icc a.lo a.hi) :=
    (convex_Icc a.lo a.hi).locallyPathConnectedSpace
  exact (hp.isCoveringMap.existsUnique_continuousMap_lifts a.path
    ⟨a.lo, le_rfl, a.lt.le⟩ s.val s.property).choose_spec.1

/-- The lifted arc as a continuous section on its embedded image. -/
def lift (a : ChartArc M) (s : π ⁻¹' {a.left}) : C(Set.range a.path, E) :=
  (a.parameterLift hp s).comp
    ⟨a.embedding.toHomeomorph.symm, a.embedding.toHomeomorph.symm.continuous⟩

theorem lift_over (a : ChartArc M) (s : π ⁻¹' {a.left})
    (x : Set.range a.path) : π (a.lift hp s x) = x.val := by
  change π (a.parameterLift hp s (a.embedding.toHomeomorph.symm x)) = x.val
  exact (congrFun (a.parameterLift_spec hp s).2 _).trans
    (congrArg Subtype.val (a.embedding.toHomeomorph.apply_symm_apply x))

@[simp] theorem lift_path (a : ChartArc M) (s : π ⁻¹' {a.left})
    (x : Icc a.lo a.hi) :
    a.lift hp s ⟨a.path x, Set.mem_range_self x⟩ = a.parameterLift hp s x := by
  change a.parameterLift hp s (a.embedding.toHomeomorph.symm _) = _
  rw [a.embedding.toHomeomorph_symm_apply]

@[simp] theorem lift_left (a : ChartArc M) (s : π ⁻¹' {a.left}) :
    a.lift hp s ⟨a.left, ⟨_, rfl⟩⟩ = s.val :=
  (a.lift_path hp s _).trans (a.parameterLift_spec hp s).1

theorem lift_right (a : ChartArc M) (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.lift hp s ⟨a.right, ⟨_, rfl⟩⟩ = a.sign hp s t • t.val := by
  let Γ : C(unitInterval, E) := (a.parameterLift hp s).comp
    ⟨Icc.convexComb ⟨a.lo, le_rfl, a.lt.le⟩ ⟨a.hi, a.lt.le, le_rfl⟩,
      Icc.continuous_convexComb _ _⟩
  have hΓ : π ∘ Γ = a.traverse := by
    funext z
    exact congrFun (a.parameterLift_spec hp s).2 _
  have h₀ : Γ 0 = s.val := by
    simpa [Γ] using (a.parameterLift_spec hp s).1
  have he := hp.isCoveringMap.monodromy_eq_apply_one hΓ h₀
  calc
    a.lift hp s ⟨a.right, ⟨_, rfl⟩⟩ = Γ 1 := by simp [Γ, right]
    _ = (endpoint hp (.mk a.traverse) s : E) := he.symm
    _ = a.sign hp s t • t.val := (classSign_spec hp (.mk a.traverse) s t).symm

end ChartArc

end Wormholes.SmoothOne
