module

public import Wormholes.SmoothPairing
public import Wormholes.SmoothArcTransport

/-!
# Intrinsic transport between the paired endpoints of a manifold component
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

namespace Classified
variable {B : Set M} (h : Classified B)

def travel (x : B) : Path x.val (h.mate x).val :=
  (h.arc x).traverse.cast (h.arc_left x).symm (h.arc_right x).symm

theorem path_range (x : B) {y : M} (γ : Path x.val y) :
    Set.range γ ⊆ Set.range (h.arc x).path := by
  rw [h.arc_range]
  exact (isConnected_range γ.continuous).subset_connectedComponent ⟨0,γ.source⟩

theorem travel_unique (x : B) (γ : Path x.val (h.mate x).val) :
    γ.Homotopic (h.travel x) :=
  (h.arc x).paths_homotopic _ _ (h.path_range _ _) (h.path_range _ _)

theorem travel_back (x : B) :
    ((h.travel (h.mate x)).cast rfl (congrArg Subtype.val (h.mate_mate x)).symm).Homotopic
      (h.travel x).symm :=
  (h.arc (h.mate x)).paths_homotopic _ _ (h.path_range _ _) (h.path_range _ _)

variable {E : Type*} [TopologicalSpace E] [MulAction ℤˣ E]
    {π : E → M} (hp : IsQuotientCoveringMap π ℤˣ) (l : ∀ x : B, π ⁻¹' {x.val})

def intervalSign (x : B) := transportSign hp (h.travel x) (l x) (l (h.mate x))

theorem intervalSign_eq (x : B) (γ : Path x.val (h.mate x).val) :
    h.intervalSign hp l x = transportSign hp γ (l x) (l (h.mate x)) :=
  (transportSign_homotopic hp (h.travel_unique x γ) _ _).symm

theorem intervalSign_reverse (x : B) :
    h.intervalSign hp l (h.mate x) = h.intervalSign hp l x := by
  let γ := (h.travel x).symm.cast rfl (congrArg Subtype.val (h.mate_mate x))
  rw [h.intervalSign_eq hp l (h.mate x) γ]
  have hrev (y z : B) (δ : Path y.val x.val) (e : z = x) :
      transportSign hp (δ.cast rfl (congrArg Subtype.val e)) (l y) (l z) =
        transportSign hp δ (l y) (l x) := by
    subst z
    rfl
  rw [hrev _ _ _ (h.mate_mate x),transportSign_reverse]
  rfl

end Classified

end Wormholes.SmoothOne
