module

public import Wormholes.IntervalPaths
public import Wormholes.IntervalComposePost

/-!
# Disjoint three-seam paths in the cylinder contraction
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel IntervalDiagram

namespace Snake
abbrev LeftAssociatedTriple (α : Type*) := (α ⊕ α) ⊕ α
abbrev Space (α : Type*) := (α ⊕ LeftAssociatedTriple α) ⊕ (LeftAssociatedTriple α ⊕ α)

def firstInclusion (i : α) : LeftAssociatedTriple α := .inl (.inl i)
def secondInclusion (i : α) : LeftAssociatedTriple α := .inl (.inr i)
def thirdInclusion (i : α) : LeftAssociatedTriple α := .inr i

def src (i : α) : Space α := .inl (.inl i)
def dst (i : α) : Space α := .inr (.inr i)
def outgoing (t : LeftAssociatedTriple α) : Space α := .inl (.inr t)
def incoming (t : LeftAssociatedTriple α) : Space α := .inr (.inl t)

def one (i : α) : SignedEndpointPair (Space α) := middle α α (firstInclusion i)
def two (i : α) : SignedEndpointPair (Space α) := middle α α (secondInclusion i)
def three (i : α) : SignedEndpointPair (Space α) := middle α α (thirdInclusion i)

def cuts (i : α) := [one i,two i,three i]

def seams (S : Finset α) : Finset (SignedEndpointPair (Space α)) :=
  S.image one ∪ S.image two ∪ S.image three

theorem mem_seams (S : Finset α) (s : SignedEndpointPair (Space α)) :
    s ∈ seams S ↔ ∃ i ∈ S, s ∈ cuts i := by
  simp only [seams,Finset.mem_union,Finset.mem_image,cuts,List.mem_cons,List.not_mem_nil,
    or_false]
  grind

theorem seams_all (α : Type*) [Finite α] :
    seams (points α) = joins α (LeftAssociatedTriple α) α := by
  ext s
  rw [mem_seams]
  simp only [joins, Finset.mem_image, mem_points,true_and]
  constructor
  · rintro ⟨i,h⟩
    simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨firstInclusion i,rfl⟩
    · exact ⟨secondInclusion i,rfl⟩
    · exact ⟨thirdInclusion i,rfl⟩
  · rintro ⟨(i|i)|i,rfl⟩ <;> exact ⟨i,by simp [cuts,one,two,three,firstInclusion,secondInclusion,thirdInclusion]⟩

theorem cuts_nodup (i : α) : (cuts i).Nodup := by
  simp [cuts,one,two,three,middle,firstInclusion,secondInclusion,thirdInclusion]

theorem seams_insert (S : Finset α) (i : α) :
    seams (insert i S) = seams S ∪ (cuts i).toFinset := by
  ext s
  simp only [mem_seams,Finset.mem_union,Finset.mem_insert,List.mem_toFinset]
  grind

theorem disjoint {S : Finset α} {i : α} (hi : i ∉ S) :
    Disjoint (seams S) (cuts i).toFinset := by
  apply Finset.disjoint_left.mpr
  intro s hs he
  obtain ⟨j,hj,h⟩ := (mem_seams _ _).mp hs
  have hji : i ≠ j := fun e => hi (e.symm ▸ hj)
  simp only [List.mem_toFinset,cuts,List.mem_cons,List.not_mem_nil,or_false] at he h
  rcases h with rfl|rfl|rfl <;> simp [one,two,three,middle,firstInclusion,secondInclusion,thirdInclusion,hji.symm] at he

def Along (p : IntervalGluingData (Space α)) (i : α) (w : ℤˣ) : Prop :=
  p.Edge (src i) (outgoing (firstInclusion i)) 1 ∧ p.Edge (incoming (firstInclusion i))
    (incoming (secondInclusion i)) (-w) ∧
  p.Edge (outgoing (secondInclusion i)) (outgoing (thirdInclusion i)) w ∧ p.Edge (incoming (thirdInclusion i))
    (dst i) 1

end Snake

end Wormholes.PinPair
