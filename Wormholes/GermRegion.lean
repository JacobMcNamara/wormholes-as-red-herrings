module

public import Wormholes.GermLocal
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Compact regions with germs of maps on their ambient neighborhoods

A rule specifies which local maps preserve the geometry. A region
retains its ambient space even at points of its frontier. A map out
of a region is represented on a neighborhood of its compact set.
Using partial functions also allows empty ambient spaces.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]

/-- Local changes admitted between the chosen ambient spaces. -/
structure Rule (X : I → Type u) [∀ i, TopologicalSpace (X i)] where
  adm : ∀ {i j}, (X i → X j) → X i → Prop
  continuous : ∀ {i j} {f : X i → X j} {x}, adm f x → ContinuousAt f x
  congr : ∀ {i j} {f g : X i → X j} {x}, adm f x → f =ᶠ[𝓝 x] g → adm g x
  identity : ∀ {i} (x : X i), adm id x
  comp : ∀ {i j k} {f : X i → X j} {g : X j → X k} {x}, adm f x → adm g (f x) →
    adm (g ∘ f) x

structure Region (admissibility : Rule X) where
  ofCompact ::
  index : I
  carrier : Set (X index)
  compact : IsCompact carrier

namespace Region

variable {admissibility : Rule X} {A B C D : Region admissibility}

structure Rep (A B : Region admissibility) where
  run : X A.index → Option (X B.index)
  localMap : ∀ x ∈ A.carrier, ∃ f : X A.index → X B.index,
    run =ᶠ[𝓝 x] (some ∘ f) ∧ f x ∈ B.carrier ∧ ∀ᶠ y in 𝓝 x, admissibility.adm f y

namespace Rep

def ofMap (f : X A.index → X B.index) (hf : MapsTo f A.carrier B.carrier)
    (h : ∀ x ∈ A.carrier, ∀ᶠ y in 𝓝 x, admissibility.adm f y) : Rep A B :=
  ⟨some ∘ f, fun x hx => ⟨f,EventuallyEq.rfl,hf hx,h x hx⟩⟩

def ident (A : Region admissibility) : Rep A A :=
  ofMap id (fun _ hx => hx) fun _ _ => Eventually.of_forall admissibility.identity

def comp (a : Rep A B) (b : Rep B C) : Rep A C where
  run x := (a.run x).bind b.run
  localMap := by
    intro x hx
    obtain ⟨f,ef,hf,af⟩ := a.localMap x hx
    obtain ⟨g,eg,hg,ag⟩ := b.localMap _ hf
    have ht := (admissibility.continuous af.self_of_nhds).tendsto
    refine ⟨g ∘ f,?_,hg,?_⟩
    · filter_upwards [ef,ht.eventually eg] with z hz he
      rw [hz]
      exact he
    · filter_upwards [af,ht.eventually ag] with z h₁ h₂
      exact admissibility.comp h₁ h₂

def Agree (a b : Rep A B) : Prop := ∀ x ∈ A.carrier, a.run =ᶠ[𝓝 x] b.run

theorem comp_congr {a a' : Rep A B} {b b' : Rep B C}
    (ha : a.Agree a') (hb : b.Agree b') : (a.comp b).Agree (a'.comp b') := by
  intro x hx
  obtain ⟨f,ef,hf,af⟩ := a.localMap x hx
  filter_upwards [ha x hx, ef, (admissibility.continuous af.self_of_nhds).tendsto.eventually (hb _ hf)]
    with z he hz hh
  change (a.run z).bind _ = (a'.run z).bind _
  rw [← he,hz]
  exact hh

def rel (A B : Region admissibility) : Setoid (Rep A B) where
  r := Agree
  iseqv := ⟨fun _ _ _ => EventuallyEq.rfl, fun h x hx => (h x hx).symm,
    fun h k x hx => (h x hx).trans (k x hx)⟩

end Rep

end Region

end Wormholes.Spatial.Germ
