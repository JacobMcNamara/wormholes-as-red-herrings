module

public import Wormholes.IntervalInsert
public import Wormholes.IntervalComposition

/-!
# Permuted seam families with two seams omitted
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open scoped Classical

variable {ι α : Type*}

/-- Join each left boundary point to its permuted right boundary point. -/
def permSeam (ι : Type*) (σ : Equiv.Perm α) (x : α) :
    SignedEndpointPair ((ι ⊕ α) ⊕ (α ⊕ ι)) := ⟨.inl (.inr x), .inr (.inl (σ x)), 1⟩

theorem permSeam_injective (ι : Type*) (σ : Equiv.Perm α) :
    Function.Injective (permSeam ι σ) := by
  intro x y h
  exact Sum.inr.inj (Sum.inl.inj (congrArg SignedEndpointPair.leftEndpoint h))

theorem permSeam_sep (ι : Type*) (σ : Equiv.Perm α) {x y : α} (h : x ≠ y) :
    (permSeam ι σ x).Sep (permSeam ι σ y) := by
  simp [permSeam, SignedEndpointPair.Sep, SignedEndpointPair.Away, h.symm]

def permJoins (ι : Type*) [Finite α] (σ : Equiv.Perm α) :
    Finset (SignedEndpointPair ((ι ⊕ α) ⊕ (α ⊕ ι))) := (points α).image (permSeam ι σ)

theorem permJoins_one (ι : Type*) [Finite α] :
    permJoins ι (1 : Equiv.Perm α) = joins ι α ι := rfl

theorem perm_ready [Finite α] (p : IntervalDiagram ((ι ⊕ α) ⊕ (α ⊕ ι)))
    (σ : Equiv.Perm α) : p.gluingData.Ready (permJoins ι σ) :=
  p.ready_image (permSeam ι σ) (fun _ => Sum.inl_ne_inr)
    (fun _ _ h => permSeam_sep ι σ h)

/-- The permuted seam family with the indicated two indices omitted. -/
def exceptTwo (ι : Type*) [Finite α] (σ : Equiv.Perm α) (x y : α) :
    Finset (SignedEndpointPair ((ι ⊕ α) ⊕ (α ⊕ ι))) :=
  (((points α).erase x).erase y).image (permSeam ι σ)

theorem exceptTwo_comm (ι : Type*) [Finite α] (σ : Equiv.Perm α) (x y : α) :
    exceptTwo ι σ x y = exceptTwo ι σ y x := by
  unfold exceptTwo
  rw [Finset.erase_right_comm]

theorem exceptTwo_subset (ι : Type*) [Finite α] (σ : Equiv.Perm α) (x y : α) :
    exceptTwo ι σ x y ⊆ permJoins ι σ :=
  Finset.image_subset_image (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _))

theorem except_ready [Finite α] (p : IntervalDiagram ((ι ⊕ α) ⊕ (α ⊕ ι)))
    (σ : Equiv.Perm α) (x y : α) : p.gluingData.Ready (exceptTwo ι σ x y) :=
  (perm_ready p σ).mono (exceptTwo_subset ι σ x y)

theorem except_can_left [Finite α] (p : IntervalDiagram ((ι ⊕ α) ⊕ (α ⊕ ι)))
    (σ : Equiv.Perm α) (x y : α) :
    (p.gluingData.glue (exceptTwo ι σ x y)).CanGlue (permSeam ι σ x) := by
  have hr := except_ready p σ x y
  have hs (s) (hs : s ∈ exceptTwo ι σ x y) : s.Sep (permSeam ι σ x) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hs
    exact permSeam_sep ι σ (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  exact ⟨Sum.inl_ne_inr,
    (hr.result_active _).mpr ⟨fun s hi => (hs s hi).1,p.full _⟩,
    (hr.result_active _).mpr ⟨fun s hi => (hs s hi).2,p.full _⟩⟩

theorem except_can_right [Finite α] (p : IntervalDiagram ((ι ⊕ α) ⊕ (α ⊕ ι)))
    (σ : Equiv.Perm α) (x y : α) :
    (p.gluingData.glue (exceptTwo ι σ x y)).CanGlue (permSeam ι σ y) := by
  rw [exceptTwo_comm ι σ x y]
  exact except_can_left p σ y x

/-- With no outer endpoints, only the endpoints of the two omitted seams remain active. -/
theorem except_active [Finite α] [IsEmpty ι]
    (p : IntervalDiagram ((ι ⊕ α) ⊕ (α ⊕ ι))) (σ : Equiv.Perm α) (x y : α)
    (t : (ι ⊕ α) ⊕ (α ⊕ ι))
    (ht : (p.gluingData.glue (exceptTwo ι σ x y)).mate t ≠ t) :
    t = (permSeam ι σ x).leftEndpoint ∨ t = (permSeam ι σ x).rightEndpoint ∨
      t = (permSeam ι σ y).leftEndpoint ∨ t = (permSeam ι σ y).rightEndpoint := by
  have ha := ((except_ready p σ x y).result_active t).mp ht |>.1
  rcases t with ((u | a) | (b | u))
  · exact isEmptyElim u
  · by_cases hx : a = x
    · subst a; exact Or.inl rfl
    by_cases hy : a = y
    · subst a; exact Or.inr (Or.inr (Or.inl rfl))
    have hm : permSeam ι σ a ∈ exceptTwo ι σ x y :=
      Finset.mem_image.mpr ⟨a,by simp [hx,hy],rfl⟩
    exact ((ha _ hm).1 rfl).elim
  · obtain ⟨a,rfl⟩ := σ.surjective b
    by_cases hx : a = x
    · subst a; exact Or.inr (Or.inl rfl)
    by_cases hy : a = y
    · subst a; exact Or.inr (Or.inr (Or.inr rfl))
    have hm : permSeam ι σ a ∈ exceptTwo ι σ x y :=
      Finset.mem_image.mpr ⟨a,by simp [hx,hy],rfl⟩
    exact ((ha _ hm).2 rfl).elim
  · exact isEmptyElim u

end Wormholes.PinPair.IntervalDiagram
