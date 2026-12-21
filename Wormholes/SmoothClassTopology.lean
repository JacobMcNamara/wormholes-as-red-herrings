module

public import Wormholes.SmoothConstantFamily

/-!
# Continuous class maps are exactly locally represented families
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable
universe v w

variable {B : Set M} {h : Classified B} {u : Reference h} {m : Ends B}

namespace CoverWithBoundaryLifts

variable {T : Type w} [TopologicalSpace T] (f : T → Classes.{v} u m)

/-- Each parameter has a neighborhood over which a single principal
cover of the product realizes the requested classes, with continuous
lifts on the boundary. No regularity of the class map is assumed. -/
def LocallyRepresented : Prop :=
  ∀ t : T, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧
    ∃ A : FamilyWithBoundaryLifts.{max v w} U u m, ∀ i : U,
      ∃ X : CoverWithBoundaryLifts.{v} u m, X.toClass = f i.val ∧ (A.fiber i).Isomorphic X

theorem locallyRepresented_of_continuous (hf : Continuous f) :
    LocallyRepresented f := by
  intro t
  let U := f ⁻¹' {f t}
  obtain ⟨X,hX⟩ := class_surjective (f t)
  refine ⟨U,(isOpen_discrete _).preimage hf,rfl,FamilyWithBoundaryLifts.constant U X,fun i => ?_⟩
  exact ⟨X,hX.trans (show f i.val = f t from i.property).symm,
    FamilyWithBoundaryLifts.constant_isomorphic U X i⟩

variable [T2Space M] [Finite B] [Finite (ClosedPart B)]

theorem continuous_iff_locallyRepresented : Continuous f ↔ LocallyRepresented f := by
  refine ⟨locallyRepresented_of_continuous f,fun hf => ?_⟩
  apply IsLocallyConstant.continuous
  intro S
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  obtain ⟨U,hU,hu,A,hA⟩ := hf t
  have he (i : U) : (A.fiber i).coordinates = readClass (f i.val) := by
    obtain ⟨X,hX,hg⟩ := hA i
    rw [← hX,readClass_toClass]
    exact hg.coordinates_eq
  let V := (fun i => (A.fiber i).coordinates) ⁻¹' {readClass (f t)}
  have hv : IsOpen V := A.coordinates _
  refine ⟨Subtype.val '' V,?_,hU.isOpenMap_subtype_val _ hv,⟨⟨t,hu⟩,he _,rfl⟩⟩
  rintro _ ⟨i,hi,rfl⟩
  have ei : f i.val = f t := readClass_injective ((he i).symm.trans hi)
  exact (mem_preimage.mpr (ei.symm ▸ (show f t ∈ S from ht)))

end CoverWithBoundaryLifts

end Wormholes.SmoothOne
