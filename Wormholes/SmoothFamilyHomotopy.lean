module

public import Wormholes.SmoothFamilySlice
public import Wormholes.SmoothClosedValues

/-!
# Deforming a section through a family of coverings
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

variable {T E : Type*} [TopologicalSpace T] [TopologicalSpace E] {p : E → T × M}
    (hp : IsCoveringMap p)

omit [TopologicalSpace T] in
theorem slice_section_iff (t : T) (S : Set M) :
    HasSection (slice p t) S ↔ ∃ f : C(S,E), ∀ x, p (f x) = (t,x.val) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨⟨fun x => (f x).val,continuous_subtype_val.comp f.continuous⟩,
      fun x => Prod.ext (f x).property (hf x)⟩
  · rintro ⟨f,hf⟩
    refine ⟨⟨fun x => ⟨f x,congrArg Prod.fst (hf x)⟩,f.continuous.subtype_mk _⟩,?_⟩
    exact fun x => congrArg Prod.snd (hf x)

include hp

theorem section_along {t t' : T} (γ : Path t t') {S : Set M}
    (hs : HasSection (slice p t) S) : HasSection (slice p t') S := by
  obtain ⟨f,hf⟩ := (slice_section_iff _ _).mp hs
  let H : C(unitInterval × S,T × M) :=
    ⟨fun x => (γ x.1,x.2.val), (γ.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩
  have h0 (x : S) : H (0,x) = p (f x) := by rw [hf]; exact Prod.ext γ.source rfl
  let F := hp.liftHomotopy H f h0
  apply (slice_section_iff _ _).mpr
  refine ⟨⟨fun x => F (1,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro x
  exact (congrFun (hp.liftHomotopy_lifts H f h0) (1,x)).trans (Prod.ext γ.target rfl)

theorem section_joined {t t' : T} (h : Joined t t') (S : Set M) :
    HasSection (slice p t) S ↔ HasSection (slice p t') S := by
  obtain ⟨γ⟩ := h
  exact ⟨section_along hp γ,section_along hp γ.symm⟩

theorem codes_joined {t t' : T} (h : Joined t t') (B : Set M) [Finite (ClosedPart B)] :
    closedCodes B (slice p t) = closedCodes B (slice p t') :=
  closedCodes_congr (Equiv.refl _) (fun c => section_joined hp h.symm c.points)

theorem value_joined [Finite (ConnectedComponents M)] {t t' : T} (h : Joined t t') :
    closedValue (slice p t) = closedValue (slice p t') :=
  congrArg PinPair.Circles.ζ (codes_joined hp h ∅)

theorem value_locallyConstant [Finite (ConnectedComponents M)] [LocallyPathConnectedSpace T] :
    IsLocallyConstant (fun t => closedValue (slice p t)) := by
  intro S
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  refine ⟨pathComponent t,?_,IsOpen.pathComponent _,mem_pathComponent_self _⟩
  intro u hu
  change closedValue (slice p u) ∈ S
  exact (value_joined hp (show Joined t u from hu)) ▸
    (show closedValue (slice p t) ∈ S from ht)

theorem continuous_closedValue [Finite (ConnectedComponents M)] [LocallyPathConnectedSpace T] :
    Continuous (fun t => closedValue (slice p t)) := (value_locallyConstant hp).continuous

end Wormholes.SmoothOne
