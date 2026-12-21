module

public import Wormholes.PinC
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The double cover Pinᶜ(V) → O(V) × U(1)

An element [p,z] acts on orthonormal frames by the image of p in O(V)
and on the complex determinant line by z². The nontrivial element of
the kernel is [−1,1] = [1,−1]. The real orientation line instead
transforms by the determinant of the orthogonal transformation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Topology

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]

/-- The character [p,z] ↦ z² on the complex determinant line of the Pinᶜ bundle. -/
def determinantCharacter : pinC V →* Circle :=
  QuotientGroup.lift (diagonal V)
    ((powMonoidHom (α := Circle) 2).comp (MonoidHom.snd _ _)) (by
      intro x hx
      rcases (mem_diagonal x).mp hx with rfl | rfl
      · exact map_one _
      · change (-1 : Circle) ^ 2 = 1
        exact Circle.ext (by simp))

variable {V}

theorem determinantCharacter_mk (p : pinPlus V) (z : Circle) : determinantCharacter V (mk V (p, z)) = z ^ 2 := rfl

theorem determinantCharacter_incl (p : pinPlus V) : determinantCharacter V (incl V p) = 1 := one_pow 2

theorem determinantCharacter_phase (z : Circle) : determinantCharacter V (phase V z) = z ^ 2 := rfl

theorem determinantCharacter_deck : determinantCharacter V (deck V) = 1 := determinantCharacter_incl _

variable (V) [FiniteDimensional ℝ V]

def frame : pinC V →* (V ≃ₗᵢ[ℝ] V) :=
  QuotientGroup.lift (diagonal V)
    ((pinProjection V).comp (MonoidHom.fst _ _)) (by
      intro x hx
      rcases (mem_diagonal x).mp hx with rfl | rfl
      · exact map_one _
      · exact pinProjection_deck)

def project : pinC V →* (V ≃ₗᵢ[ℝ] V) × Circle := (frame V).prod (determinantCharacter V)

variable {V}

theorem frame_mk (p : pinPlus V) (z : Circle) :
    frame V (mk V (p, z)) = pinProjection V p := rfl

theorem frame_incl (p : pinPlus V) : frame V (incl V p) = pinProjection V p := rfl

theorem frame_phase (z : Circle) : frame V (phase V z) = 1 := map_one (pinProjection V)

theorem frame_deck : frame V (deck V) = 1 := pinProjection_deck

theorem project_mk (p : pinPlus V) (z : Circle) :
    project V (mk V (p, z)) = (pinProjection V p, z ^ 2) := rfl

theorem project_deck : project V (deck V) = 1 := Prod.ext frame_deck determinantCharacter_deck

theorem continuous_frame : Continuous (frame V) := by
  rw [(QuotientGroup.isQuotientMap_mk (diagonal V)).continuous_iff]
  exact pinProjection_continuous.comp continuous_fst

theorem continuous_determinantCharacter : Continuous (determinantCharacter V) := by
  rw [(QuotientGroup.isQuotientMap_mk (diagonal V)).continuous_iff]
  exact continuous_snd.pow 2

theorem continuous_project : Continuous (project V) :=
  continuous_frame.prodMk continuous_determinantCharacter

theorem project_surjective : Function.Surjective (project V) := by
  rintro ⟨q, w⟩
  obtain ⟨p, rfl⟩ := pinProjection_surjective q
  obtain ⟨z, rfl⟩ := (Circle.isQuotientCoveringMap_npow 2).toIsQuotientMap.surjective w
  exact ⟨mk V (p, z), rfl⟩

theorem project_kernel (x : pinC V) :
    project V x = 1 ↔ x = 1 ∨ x = deck V := by
  constructor
  · obtain ⟨⟨p, z⟩, rfl⟩ := mk_surjective x
    intro h
    have hp : p = 1 ∨ p = pinDeck V :=
      ((pinProjection_kernel p).mp (congrArg Prod.fst h)).imp Subtype.ext Subtype.ext
    have hz : z = 1 ∨ z = -1 := by
      have he : z ^ 2 = 1 := congrArg Prod.snd h
      have hc : (z : ℂ) ^ 2 = 1 := congrArg ((↑) : Circle → ℂ) he
      exact (sq_eq_one_iff.mp hc).imp Circle.ext Circle.ext
    rcases hp with rfl | rfl <;> rcases hz with rfl | rfl
    · exact .inl (map_one (mk V))
    · exact .inr deck_phase.symm
    · exact .inr rfl
    · left
      rw [← map_one (mk V), mk_eq_iff]
      exact .inr (one_mul _).symm
  · rintro (rfl | rfl)
    · exact map_one _
    · exact project_deck

theorem project_fiber (x y : pinC V) :
    project V x = project V y ↔ x = y ∨ x = deck V * y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, project_kernel, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul]

theorem project_discrete_kernel : IsDiscrete ((project V).ker : Set (pinC V)) := by
  have hf : ({1, deck V} : Set (pinC V)).Finite := (Set.finite_singleton _).insert _
  exact (hf.subset (fun x hx => (project_kernel x).mp hx)).isDiscrete

theorem project_covering : IsCoveringMap (project V) := by
  have hc := continuous_project (V := V)
  have hq := hc.isClosedMap.isQuotientMap hc project_surjective
  exact (hq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    project_discrete_kernel).isCoveringMap

end Wormholes.PinPlus.PinC
