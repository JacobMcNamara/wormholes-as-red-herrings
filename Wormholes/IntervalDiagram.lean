module

public import Wormholes.IntervalUnion
public import Wormholes.IntervalConfluence

/-!
# Complete matchings and their signed changes of boundary
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel

/-- A matching on all the given interval endpoints, with closed components. -/
@[ext] structure IntervalDiagram (α : Type*) where
  gluingData : IntervalGluingData α
  valid : gluingData.Valid
  full : ∀ x, gluingData.mate x ≠ x

namespace IntervalDiagram

abbrev IntervalBordism (α β : Type*) := IntervalDiagram (α ⊕ β)

variable {γ : Type*} (p : IntervalDiagram α)

def sum (q : IntervalDiagram β) : IntervalDiagram (α ⊕ β) where
  gluingData := p.gluingData.sum q.gluingData
  valid := p.valid.sum q.valid
  full := by
    rintro (x|x)
    · exact fun he => p.full x (Sum.inl.inj he)
    · exact fun he => q.full x (Sum.inr.inj he)

def transport (f : Signed α β) : IntervalDiagram β where
  gluingData := p.gluingData.transport f
  valid := p.valid.transport f
  full := by
    intro y
    obtain ⟨x,rfl⟩ := f.pointEquiv.surjective y
    simpa using p.full x

@[simp] theorem sum_gluingData (q : IntervalDiagram β) :
    (p.sum q).gluingData = p.gluingData.sum q.gluingData := rfl

@[simp] theorem transport_gluingData (f : Signed α β) :
    (p.transport f).gluingData = p.gluingData.transport f := rfl

@[simp] theorem transport_ident : p.transport (Signed.ident α) = p :=
  IntervalDiagram.ext (p.gluingData.transport_ident)

theorem transport_comp (g : Signed β γ) (f : Signed α β) :
    p.transport (Signed.comp g f) = (p.transport f).transport g :=
  IntervalDiagram.ext (p.gluingData.transport_comp g f)

@[simp] theorem transport_inv (f : Signed α β) : (p.transport f).transport (Signed.inv f) = p :=
  IntervalDiagram.ext (p.gluingData.transport_inv f)

def reindex (f : Signed α β) : IntervalDiagram α ≃ IntervalDiagram β where
  toFun p := p.transport f
  invFun q := q.transport (Signed.inv f)
  left_inv p := p.transport_inv f
  right_inv q := by dsimp only; rw [← transport_comp, Signed.comp_inv, transport_ident]

/-- The finite set of points, independent of enumeration. -/
def points (α : Type*) [Finite α] : Finset α := Set.finite_univ.toFinset

@[simp] theorem mem_points [Finite α] (x : α) : x ∈ points α := by simp [points]

theorem ready_image [Finite β] (s : β → SignedEndpointPair α) (h : ∀ x, (s x).leftEndpoint ≠ (s x).rightEndpoint)
    (k : ∀ x y, x ≠ y → (s x).Sep (s y)) :
    p.gluingData.Ready ((points β).image s) := by
  apply IntervalGluingData.ready_of p.valid
  · intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨h x,p.full _,p.full _⟩
  · intro t ht u hu hn
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hu
    exact k x y (fun hxy => hn (congrArg s hxy))

end IntervalDiagram

end Wormholes.PinPair
