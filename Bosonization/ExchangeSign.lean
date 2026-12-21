module

public import Bosonization.TensorPresentation
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The sign in the bosonization symmetry

Use the even and odd summands in the first factor. On the odd summand
apply parity on the second factor. The balanced expression in the other
factor gives compatibility with the original symmetry.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TensorPresentation

variable {K : Type*} [Category* K] [Preadditive K] (T : TensorPresentation K)
  (v : @MonoidalPreadditive K _ _ T.monoidal)
  (p n t : ∀ X : K, X ⟶ X)

local infixr:70 " ⊠ " => T.obj
local infixr:70 " ⊠ₘ " => T.map

def exchangeSign (X Y : K) : X ⊠ Y ⟶ X ⊠ Y :=
  (p X ⊠ₘ 𝟙 Y) + (n X ⊠ₘ t Y)

local notation "σ" => T.exchangeSign p n t

def signedSwap (X Y : K) : X ⊠ Y ⟶ Y ⊠ X :=
  σ X Y ≫ (T.swap X Y).hom

theorem exchangeSign_natural
    (hp : ∀ {A B : K} (f : A ⟶ B), f ≫ p B = p A ≫ f)
    (hn : ∀ {A B : K} (f : A ⟶ B), f ≫ n B = n A ≫ f)
    (ht : ∀ {A B : K} (f : A ⟶ B), f ≫ t B = t A ≫ f)
    {A B X Y : K} (f : A ⟶ X) (g : B ⟶ Y) :
    (f ⊠ₘ g) ≫ σ X Y = σ A B ≫ (f ⊠ₘ g) := by
  simp only [exchangeSign, Preadditive.comp_add, Preadditive.add_comp, ← T.comp,
    Category.comp_id, Category.id_comp, hp, hn, ht]

theorem signedSwap_natural
    (hp : ∀ {A B : K} (f : A ⟶ B), f ≫ p B = p A ≫ f)
    (hn : ∀ {A B : K} (f : A ⟶ B), f ≫ n B = n A ≫ f)
    (ht : ∀ {A B : K} (f : A ⟶ B), f ≫ t B = t A ≫ f)
    {A B X Y : K} (f : A ⟶ X) (g : B ⟶ Y) :
    (f ⊠ₘ g) ≫ T.signedSwap p n t X Y = T.signedSwap p n t A B ≫ (g ⊠ₘ f) := by
  rw [signedSwap, signedSwap, ← Category.assoc, T.exchangeSign_natural p n t hp hn ht,
    Category.assoc, T.swap_nat, Category.assoc]

include v in
theorem exchangeSign_square
    (hpp : ∀ X, p X ≫ p X = p X) (hnn : ∀ X, n X ≫ n X = n X)
    (hpn : ∀ X, p X ≫ n X = 0) (hnp : ∀ X, n X ≫ p X = 0)
    (hs : ∀ X, p X + n X = 𝟙 X) (ht : ∀ X, t X ≫ t X = 𝟙 X)
    (X Y : K) : σ X Y ≫ σ X Y = 𝟙 (X ⊠ Y) := by
  let : MonoidalCategory K := T.monoidal
  let : MonoidalPreadditive K := v
  have hz (f : Y ⟶ Y) : ((0 : X ⟶ X) ⊠ₘ f) = 0 := MonoidalPreadditive.zero_tensor f
  have ha : ((p X + n X) ⊠ₘ 𝟙 Y) = (p X ⊠ₘ 𝟙 Y) + (n X ⊠ₘ 𝟙 Y) :=
    MonoidalPreadditive.add_tensor (p X) (n X) (𝟙 Y)
  simp only [exchangeSign, Preadditive.add_comp, Preadditive.comp_add, ← T.comp, hpp, hnn,
    hpn, hnp, ht, Category.id_comp, Category.comp_id, hz, zero_add, add_zero, ← ha, hs, T.id]

theorem exchangeSign_swap
    (hb : ∀ X Y, σ X Y = (𝟙 X ⊠ₘ p Y) + (t X ⊠ₘ n Y))
    (X Y : K) :
    σ X Y ≫ (T.swap X Y).hom = (T.swap X Y).hom ≫ σ Y X := by
  rw [hb Y X, exchangeSign, Preadditive.add_comp, Preadditive.comp_add, T.swap_nat, T.swap_nat]

theorem signedSwap_square
    (hb : ∀ X Y, σ X Y = (𝟙 X ⊠ₘ p Y) + (t X ⊠ₘ n Y))
    (hh : ∀ X Y, σ X Y ≫ σ X Y = 𝟙 (X ⊠ Y))
    (X Y : K) :
    T.signedSwap p n t X Y ≫ T.signedSwap p n t Y X = 𝟙 (X ⊠ Y) := by
  rw [signedSwap, signedSwap, T.exchangeSign_swap p n t hb X Y, Category.assoc,
    ← Category.assoc (σ Y X), hh, Category.id_comp, T.symmetry]

include v in
/-- On invariant pairs the two-leg correction reduces to parity on the first leg. -/
theorem exchangeSign_pair
    (hd : ∀ X, p X - n X = t X)
    (hpn : ∀ X, p X ≫ n X = 0) (hnn : ∀ X, n X ≫ n X = n X)
    (ht : ∀ X, t X ≫ t X = 𝟙 X)
    {X Y A : K} (c : A ⟶ X ⊠ Y) (hc : c ≫ (t X ⊠ₘ t Y) = c) :
    c ≫ σ X Y = c ≫ (t X ⊠ₘ 𝟙 Y) := by
  let : MonoidalCategory K := T.monoidal
  let : MonoidalPreadditive K := v
  have ht' : p X + t X ≫ n X = t X := by
    rw [← hd X, Preadditive.sub_comp, hpn, hnn, zero_sub, sub_eq_add_neg]
  have he : c ≫ (n X ⊠ₘ t Y) = c ≫ ((t X ≫ n X) ⊠ₘ 𝟙 Y) :=
    calc
      _ = (c ≫ (t X ⊠ₘ t Y)) ≫ (n X ⊠ₘ t Y) := by rw [hc]
      _ = _ := by rw [Category.assoc, ← T.comp, ht]
  have ha : ((p X + t X ≫ n X) ⊠ₘ 𝟙 Y) =
      (p X ⊠ₘ 𝟙 Y) + ((t X ≫ n X) ⊠ₘ 𝟙 Y) :=
    MonoidalPreadditive.add_tensor (p X) (t X ≫ n X) (𝟙 Y)
  rw [exchangeSign, Preadditive.comp_add, he, ← Preadditive.comp_add, ← ha, ht']

end Wormholes.TensorPresentation

namespace Bosonization.TensorPresentation

export Wormholes.TensorPresentation (exchangeSign signedSwap exchangeSign_natural
  signedSwap_natural exchangeSign_square exchangeSign_swap signedSwap_square exchangeSign_pair)

end Bosonization.TensorPresentation
