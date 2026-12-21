module

public import Wormholes.BUBarCoherenceExtension
public import Wormholes.BUBarFiniteTests

/-!
# A strong symmetric monoidal structure from comparisons on test objects

The maps themselves are given on all objects. Fullness and the double
isomorphism allow each coherence diagram to be checked on the indicated
family of sources. This never dualizes an arbitrary infinite object.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TensorPresentation

set_option maxHeartbeats 50000

variable {K : Type*} [Category* K] (T : TensorPresentation K) (J : K → Prop)
  (endofunctor : K ⥤ K) (u : T.one ≅ endofunctor.obj T.one)
  (m : ∀ X Y, T.obj (endofunctor.obj X) (endofunctor.obj Y) ≅ endofunctor.obj (T.obj X Y))

local infixr:70 " ⊠ " => T.obj
local infixr:70 " ⊠ₘ " => T.map
local notation "Bʳ" => endofunctor.obj
local notation "bʳ" => endofunctor.map

/-- Joint detection of maps out of tensor products of length at most three. -/
structure TensorTests : Prop where
  single : ∀ {X W : K} (f g : X ⟶ W),
    (∀ {A}, J A → ∀ a : A ⟶ X, a ≫ f = a ≫ g) → f = g
  pair : ∀ {X Y W : K} (f g : X ⊠ Y ⟶ W),
    (∀ {A B}, J A → J B → ∀ (a : A ⟶ X) (b : B ⟶ Y), (a ⊠ₘ b) ≫ f = (a ⊠ₘ b) ≫ g) → f = g
  triple : ∀ {X Y V W : K} (f g : (X ⊠ Y) ⊠ V ⟶ W),
    (∀ {A B C}, J A → J B → J C → ∀ (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ V),
      ((a ⊠ₘ b) ⊠ₘ c) ≫ f = ((a ⊠ₘ b) ⊠ₘ c) ≫ g) → f = g

/-- Naturality is global. The four coherence identities are restricted to J. -/
structure BarDiagrams : Prop where
  natural : ∀ {A B X Y} (a : A ⟶ X) (b : B ⟶ Y),
    (bʳ a ⊠ₘ bʳ b) ≫ (m X Y).hom = (m A B).hom ≫ bʳ (a ⊠ₘ b)
  left : ∀ {X}, J X → (T.left (Bʳ X)).inv =
      (u.hom ⊠ₘ 𝟙 (Bʳ X)) ≫ (m T.one X).hom ≫ bʳ (T.left X).inv
  right : ∀ {X}, J X → (T.right (Bʳ X)).inv =
      (𝟙 (Bʳ X) ⊠ₘ u.hom) ≫ (m X T.one).hom ≫ bʳ (T.right X).inv
  assoc : ∀ {X Y V}, J X → J Y → J V → ((m X Y).hom ⊠ₘ 𝟙 (Bʳ V)) ≫ (m (X ⊠ Y) V).hom ≫ bʳ (T.assoc X Y V).hom =
      (T.assoc (Bʳ X) (Bʳ Y) (Bʳ V)).hom ≫ (𝟙 (Bʳ X) ⊠ₘ (m Y V).hom) ≫ (m X (Y ⊠ V)).hom
  swap : ∀ {X Y}, J X → J Y → (m X Y).hom ≫ bʳ (T.swap X Y).hom =
      (T.swap (Bʳ X) (Bʳ Y)).hom ≫ (m Y X).hom

variable [endofunctor.Full] (e : 𝟭 K ≅ endofunctor ⋙ endofunctor) (hG : ∀ {A}, J A → J (endofunctor.obj A))
  (s : T.TensorTests J) (d : T.BarDiagrams J endofunctor u m)

/-- The original unit and tensor isomorphisms with their full coherence laws. -/
def barCore :
    letI : MonoidalCategory K := T.monoidal
    endofunctor.CoreMonoidal := by
  letI : MonoidalCategory K := T.monoidal
  have single := @bar_ext_one K _ J endofunctor _ e hG s.single
  refine {
    εIso := u, μIso := m, μIso_hom_natural_left := ?_, μIso_hom_natural_right := ?_,
    associativity := ?_, left_unitality := ?_, right_unitality := ?_ }
  · intro X Y f V
    have k := d.natural f (𝟙 V)
    rw [endofunctor.map_id] at k
    exact k
  · intro X Y V f
    have k := d.natural (𝟙 V) f
    rw [endofunctor.map_id] at k
    exact k
  · exact T.extend_bar_assoc J endofunctor m d.natural (T.bar_ext_three J endofunctor e hG s.triple) d.assoc
  · exact T.extend_bar_left J endofunctor u m d.natural single d.left
  · exact T.extend_bar_right J endofunctor u m d.natural single d.right

@[instance_reducible] def barBraided :
    letI : MonoidalCategory K := T.monoidal
    letI := T.symmetric
    endofunctor.Braided := by
  letI : MonoidalCategory K := T.monoidal
  letI := T.symmetric
  let c := T.barCore J endofunctor u m e hG s d
  exact {
    toMonoidal := c.toMonoidal,
    braided := T.extend_bar_swap J endofunctor m d.natural (T.bar_ext_two J endofunctor e hG s.pair) d.swap }

include e hG s d

theorem barBraided_ε :
    letI : MonoidalCategory K := T.monoidal
    letI := T.symmetric
    letI := T.barBraided J endofunctor u m e hG s d
    Functor.LaxMonoidal.ε endofunctor = u.hom := rfl

theorem barBraided_μ (X Y : K) :
    letI : MonoidalCategory K := T.monoidal
    letI := T.symmetric
    letI := T.barBraided J endofunctor u m e hG s d
    Functor.LaxMonoidal.μ endofunctor X Y = (m X Y).hom := rfl

end Wormholes.TensorPresentation
