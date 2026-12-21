module

public import Mathlib

/-!
# Signed bijections and faithful carriers

A signed bijection is an ordinary bijection together with one sign at each
source point. Its action on sign-labelled points is faithful. No finiteness
assumption is needed for the constructions or their structural laws.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

@[ext]
structure Signed (α β : Type*) where
  pointEquiv : α ≃ β
  weight : α → ℤˣ

namespace Signed

variable {α β γ δ ε ζ : Type*}

def ident (α : Type*) : Signed α α := ⟨Equiv.refl α, fun _ => 1⟩

def comp (g : Signed β γ) (f : Signed α β) : Signed α γ :=
  ⟨f.pointEquiv.trans g.pointEquiv, fun x => g.weight (f.pointEquiv x) * f.weight x⟩

def inv (f : Signed α β) : Signed β α :=
  ⟨f.pointEquiv.symm, fun y => (f.weight (f.pointEquiv.symm y))⁻¹⟩

def pair (f : Signed α β) (g : Signed γ δ) : Signed (α ⊕ γ) (β ⊕ δ) :=
  ⟨Equiv.sumCongr f.pointEquiv g.pointEquiv, Sum.elim f.weight g.weight⟩

/-- The signed bijection with underlying bijection e and sign +1 at every point. -/
def withPositiveSigns (e : α ≃ β) : Signed α β := ⟨e, fun _ => 1⟩

def twist (α : Type*) : Signed α α := ⟨Equiv.refl α, fun _ => -1⟩

@[simp] theorem ident_pointEquiv_apply (x : α) : (ident α).pointEquiv x = x := rfl
@[simp] theorem ident_weight (x : α) : (ident α).weight x = 1 := rfl
@[simp] theorem comp_pointEquiv_apply (g : Signed β γ) (f : Signed α β) (x : α) :
    (comp g f).pointEquiv x = g.pointEquiv (f.pointEquiv x) := rfl
@[simp] theorem comp_weight (g : Signed β γ) (f : Signed α β) (x : α) :
    (comp g f).weight x = g.weight (f.pointEquiv x) * f.weight x := rfl
@[simp] theorem inv_pointEquiv_apply (f : Signed α β) (y : β) : (inv f).pointEquiv y = f.pointEquiv.symm y := rfl
@[simp] theorem inv_weight (f : Signed α β) (y : β) :
    (inv f).weight y = (f.weight (f.pointEquiv.symm y))⁻¹ := rfl
@[simp] theorem withPositiveSigns_pointEquiv (e : α ≃ β) : (withPositiveSigns e).pointEquiv = e := rfl
@[simp] theorem withPositiveSigns_weight (e : α ≃ β) (x : α) : (withPositiveSigns e).weight x = 1 := rfl
@[simp] theorem twist_pointEquiv_apply (x : α) : (twist α).pointEquiv x = x := rfl
@[simp] theorem twist_weight (x : α) : (twist α).weight x = -1 := rfl

@[simp] theorem inv_comp (f : Signed α β) : comp (inv f) f = ident α := by
  apply Signed.ext
  · ext x
    simp
  · funext x
    simp

@[simp] theorem comp_inv (f : Signed α β) : comp f (inv f) = ident β := by
  apply Signed.ext
  · ext x
    simp
  · funext x
    simp

@[simp] theorem ident_comp (f : Signed α β) : comp (ident β) f = f := by
  apply Signed.ext
  · ext x
    simp
  · funext x
    simp

@[simp] theorem comp_ident (f : Signed α β) : comp f (ident α) = f := by
  apply Signed.ext
  · ext x
    simp
  · funext x
    simp

theorem comp_assoc (h : Signed γ δ) (g : Signed β γ) (f : Signed α β) :
    comp (comp h g) f = comp h (comp g f) := by
  apply Signed.ext
  · rfl
  · funext x
    simp [mul_assoc]

@[simp] theorem twist_invol (α : Type*) : comp (twist α) (twist α) = ident α := by
  apply Signed.ext
  · rfl
  · funext x
    simp

theorem twist_pair (α β : Type*) : twist (α ⊕ β) = pair (twist α) (twist β) := by
  apply Signed.ext
  · ext x
    cases x <;> rfl
  · funext x
    cases x <;> rfl

@[simp] theorem withPositiveSigns_comp (g : β ≃ γ) (f : α ≃ β) :
    comp (withPositiveSigns g) (withPositiveSigns f) = withPositiveSigns (f.trans g) := by
  apply Signed.ext
  · rfl
  · funext x
    simp

theorem pair_ident (α β : Type*) : pair (ident α) (ident β) = ident (α ⊕ β) := by
  apply Signed.ext
  · ext x
    cases x <;> rfl
  · funext x
    cases x <;> rfl

theorem pair_comp (g : Signed β γ) (f : Signed α β)
    (g' : Signed ε ζ) (f' : Signed δ ε) :
    pair (comp g f) (comp g' f') = comp (pair g g') (pair f f') := by
  apply Signed.ext
  · ext x
    cases x <;> rfl
  · funext x
    cases x <;> rfl

/-- The action retains both the point and its transported sign. -/
def act (f : Signed α β) : (α × ℤˣ) ≃ (β × ℤˣ) where
  toFun x := (f.pointEquiv x.1, f.weight x.1 * x.2)
  invFun y := (f.pointEquiv.symm y.1, (f.weight (f.pointEquiv.symm y.1))⁻¹ * y.2)
  left_inv := by
    rintro ⟨x, s⟩
    simp only [Equiv.symm_apply_apply, inv_mul_cancel_left]
  right_inv := by
    rintro ⟨y, s⟩
    simp only [Equiv.apply_symm_apply, mul_inv_cancel_left]

@[simp] theorem act_apply (f : Signed α β) (x : α) (s : ℤˣ) :
    act f (x, s) = (f.pointEquiv x, f.weight x * s) := rfl

theorem faithful : Function.Injective (act : Signed α β → ((α × ℤˣ) ≃ (β × ℤˣ))) := by
  intro f g he
  have hp (x : α) := congrArg (fun e : (α × ℤˣ) ≃ (β × ℤˣ) => e (x, 1)) he
  apply Signed.ext
  · ext x
    exact congrArg Prod.fst (hp x)
  · funext x
    simpa only [act_apply, mul_one] using congrArg Prod.snd (hp x)

theorem ext_act {f g : Signed α β} (h : ∀ x, act f x = act g x) : f = g :=
  faithful (Equiv.ext h)

@[simp] theorem act_ident (α : Type*) (x : α × ℤˣ) : act (ident α) x = x := by
  rcases x with ⟨x, s⟩
  simp

theorem act_comp (g : Signed β γ) (f : Signed α β) (x : α × ℤˣ) :
    act (comp g f) x = act g (act f x) := by
  rcases x with ⟨x, s⟩
  simp [mul_assoc]

@[simp] theorem act_withPositiveSigns (e : α ≃ β) (x : α × ℤˣ) :
    act (withPositiveSigns e) x = (e x.1, x.2) := by
  rcases x with ⟨x, s⟩
  simp

/-- A sign-labelled point in a disjoint union belongs to exactly one summand. -/
def split (α β : Type*) : ((α ⊕ β) × ℤˣ) ≃ ((α × ℤˣ) ⊕ (β × ℤˣ)) :=
  Equiv.sumProdDistrib α β ℤˣ

theorem act_pair (f : Signed α β) (g : Signed γ δ) (z : (α × ℤˣ) ⊕ (γ × ℤˣ)) :
    act (pair f g) ((split α γ).symm z) =
      (split β δ).symm (Sum.map (act f) (act g) z) := by
  rcases z with ⟨x, s⟩ | ⟨y, s⟩ <;> rfl

def unitL (α : Type*) : Signed α (Empty ⊕ α) := withPositiveSigns (Equiv.emptySum Empty α).symm
def unitR (α : Type*) : Signed α (α ⊕ Empty) := withPositiveSigns (Equiv.sumEmpty α Empty).symm
def assoc (α β γ : Type*) : Signed ((α ⊕ β) ⊕ γ) (α ⊕ (β ⊕ γ)) :=
  withPositiveSigns (Equiv.sumAssoc α β γ)
def reassoc (α β γ : Type*) : Signed (α ⊕ (β ⊕ γ)) ((α ⊕ β) ⊕ γ) :=
  withPositiveSigns (Equiv.sumAssoc α β γ).symm
def swap (α β : Type*) : Signed (α ⊕ β) (β ⊕ α) := withPositiveSigns (Equiv.sumComm α β)

theorem act_unitL (α : Type*) (x : α × ℤˣ) :
    act (unitL α) x = (split Empty α).symm (Sum.inr x) := by
  rcases x with ⟨x, s⟩
  simp [unitL, split]

theorem act_unitR (α : Type*) (x : α × ℤˣ) :
    act (unitR α) x = (split α Empty).symm (Sum.inl x) := by
  rcases x with ⟨x, s⟩
  simp [unitR, split]

theorem act_assoc (α β γ : Type*) (z : ((α × ℤˣ) ⊕ (β × ℤˣ)) ⊕ (γ × ℤˣ)) :
    act (assoc α β γ)
      ((split (α ⊕ β) γ).symm (Sum.map (split α β).symm id z)) =
      (split α (β ⊕ γ)).symm
        (Sum.map id (split β γ).symm ((Equiv.sumAssoc _ _ _) z)) := by
  rcases z with (⟨x, s⟩ | ⟨y, s⟩) | ⟨z, s⟩ <;> simp [assoc, split]

theorem act_reassoc (α β γ : Type*) (z : (α × ℤˣ) ⊕ ((β × ℤˣ) ⊕ (γ × ℤˣ))) :
    act (reassoc α β γ)
      ((split α (β ⊕ γ)).symm (Sum.map id (split β γ).symm z)) =
      (split (α ⊕ β) γ).symm
        (Sum.map (split α β).symm id ((Equiv.sumAssoc _ _ _).symm z)) := by
  rcases z with ⟨x, s⟩ | (⟨y, s⟩ | ⟨z, s⟩) <;> simp [reassoc, split]

theorem act_swap (α β : Type*) (z : (α × ℤˣ) ⊕ (β × ℤˣ)) :
    act (swap α β) ((split α β).symm z) = (split β α).symm z.swap := by
  rcases z with ⟨x, s⟩ | ⟨y, s⟩ <;> simp [swap, split]

end Signed
end Wormholes.SignModel
