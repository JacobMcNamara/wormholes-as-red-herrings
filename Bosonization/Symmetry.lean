module

public import Bosonization.ParityProjectors
public import Bosonization.ExchangeSign
public import Bosonization.Balance
public import Bosonization.Hexagon
public import Bosonization.SymmetryOfForward

/-!
# Bosonization by a monoidal natural involution

Only the exchange is changed. The tensor bifunctor, associativity and
unit constraints of the given presentation remain unchanged. The
involution acts on each mixed-parity object without a splitting choice.
-/

@[expose] public noncomputable section

open CategoryTheory Bosonization

namespace Wormholes.TensorPresentation

variable {K : Type*} [Category* K] [Preadditive K] [Linear ℂ K]
  (T : TensorPresentation K) (v : @MonoidalPreadditive K _ _ T.monoidal)
  (w : @MonoidalLinear ℂ _ K _ _ _ T.monoidal v)
  (t : ∀ X : K, X ⟶ X)
  (hn : ∀ {A B : K} (f : A ⟶ B), f ≫ t B = t A ≫ f)
  (hi : ∀ X, t X ≫ t X = 𝟙 X)
  (hm : ∀ X Y, t (T.obj X Y) = T.map (t X) (t Y))

local infixr:70 " ⊠ " => T.obj
local infixr:70 " ⊠ₘ " => T.map
local notation "σ" => T.exchangeSign (evenPart t) (oddPart t) t
local notation "sᵇ" => T.signedSwap (evenPart t) (oddPart t) t

include w in
theorem exchangeSign_eq (X Y : K) :
    σ X Y = 𝟙 (X ⊠ Y) - (2 : ℂ) • (oddPart t X ⊠ₘ oddPart t Y) :=
  T.boson_correction v w t (evenPart t) (oddPart t) (fun _ => rfl) (fun _ => rfl) X Y

include hi v in
theorem exchangeSign_involutive (X Y : K) : σ X Y ≫ σ X Y = 𝟙 (X ⊠ Y) :=
  T.exchangeSign_square v _ _ _ (evenPart_idempotent t hi) (oddPart_idempotent t hi)
    (evenPart_comp_oddPart t hi) (oddPart_comp_evenPart t hi) (evenPart_add_oddPart t) hi X Y

include hi hn hm v in
theorem exchangeSign_on_pair (hu : t T.one = 𝟙 T.one)
    {X Y : K} (c : T.one ⟶ X ⊠ Y) :
    c ≫ σ X Y = c ≫ (t X ⊠ₘ 𝟙 Y) :=
  T.exchangeSign_pair v _ _ _ (evenPart_sub_oddPart t) (evenPart_comp_oddPart t hi)
    (oddPart_idempotent t hi) hi c (by rw [← hm, hn, hu, Category.id_comp])

include w hi in
theorem signedSwap_involutive (X Y : K) : sᵇ X Y ≫ sᵇ Y X = 𝟙 (X ⊠ Y) :=
  T.signedSwap_square _ _ _ (T.boson_balance v w t (evenPart t) (oddPart t)
    (fun _ => rfl) (fun _ => rfl)) (T.exchangeSign_involutive v t hi) X Y

def bosonized : TensorPresentation K :=
  T.withSymmetry sᵇ
    (fun f g => T.signedSwap_natural _ _ _ (evenPart_natural t hn) (oddPart_natural t hn) hn f g)
    (T.signedSwap_involutive v w t hi)
    (T.boson_forward v (evenPart t) (oddPart t) t sᵇ (fun _ _ => rfl) hm
      (evenPart_idempotent t hi) (oddPart_idempotent t hi)
      (evenPart_comp_oddPart t hi) (oddPart_comp_evenPart t hi))

@[instance_reducible] def bosonSymmetric :
    letI : MonoidalCategory K := T.monoidal
    SymmetricCategory K :=
  (T.bosonized v w t hn hi hm).symmetric

theorem bosonSymmetric_hom (X Y : K) :
    letI : MonoidalCategory K := T.monoidal
    letI := T.bosonSymmetric v w t hn hi hm
    (β_ X Y).hom = (𝟙 (X ⊠ Y) - (2 : ℂ) • (oddPart t X ⊠ₘ oddPart t Y)) ≫ (T.swap X Y).hom :=
  congrArg (fun f => f ≫ (T.swap X Y).hom) (T.exchangeSign_eq v w t X Y)

theorem bosonized_twice (X Y : K) :
    ((T.bosonized v w t hn hi hm).signedSwap (evenPart t) (oddPart t) t X Y) = (T.swap X Y).hom := by
  change σ X Y ≫ σ X Y ≫ (T.swap X Y).hom = _
  rw [← Category.assoc, T.exchangeSign_involutive v t hi, Category.id_comp]

end Wormholes.TensorPresentation

namespace Bosonization.TensorPresentation

export Wormholes.TensorPresentation (exchangeSign_eq exchangeSign_involutive exchangeSign_on_pair
  signedSwap_involutive bosonized bosonSymmetric bosonSymmetric_hom bosonized_twice)

end Bosonization.TensorPresentation
