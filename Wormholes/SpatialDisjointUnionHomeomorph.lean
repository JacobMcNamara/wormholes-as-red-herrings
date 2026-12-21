module

public import Mathlib

/-!
# Homeomorphisms of disjoint unions of connected spaces

A homeomorphism of coproducts uniquely permutes their nonempty connected
summands and restricts to a homeomorphism on each summand.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial

open Topology

variable {I J : Type*} (X : I → Type*) (Y : J → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ j, TopologicalSpace (Y j)]

/-- Assemble a permutation of indices and homeomorphisms of the summands. -/
def sigmaHomeomorph (e : I ≃ J) (h : ∀ i, X i ≃ₜ Y (e i)) :
    (Σ i, X i) ≃ₜ (Σ j, Y j) :=
  (IsHomeomorph.sigmaMap e.bijective (fun i => (h i).isHomeomorph)).homeomorph _

@[simp] theorem sigmaHomeomorph_apply (e : I ≃ J) (h : ∀ i, X i ≃ₜ Y (e i))
    (i : I) (x : X i) : sigmaHomeomorph X Y e h ⟨i, x⟩ = ⟨e i, h i x⟩ := rfl

theorem sigmaHomeomorph_injective [∀ i, Nonempty (X i)] :
    Function.Injective (fun p : Σ e : I ≃ J, ∀ i, X i ≃ₜ Y (e i) =>
      sigmaHomeomorph X Y p.1 p.2) := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ hh
  have he : e = e' := by
    apply Equiv.ext
    intro i
    let x : X i := Classical.choice inferInstance
    exact congrArg Sigma.fst (congrArg (fun k => k ⟨i, x⟩) hh)
  subst e'
  have hh' : h = h' := by
    funext i
    apply Homeomorph.ext
    intro x
    exact sigma_mk_injective (congrArg (fun k => k ⟨i, x⟩) hh)
  subst h'
  rfl

theorem sigmaHomeomorph_surjective [∀ i, ConnectedSpace (X i)]
    [∀ j, ConnectedSpace (Y j)] :
    Function.Surjective (fun p : Σ e : I ≃ J, ∀ i, X i ≃ₜ Y (e i) =>
      sigmaHomeomorph X Y p.1 p.2) := by
  intro H
  choose k f hf hfun using fun i : I =>
    (H.continuous.comp (continuous_sigmaMk (i := i))).exists_lift_sigma
  choose l g hg hgun using fun j : J =>
    (H.symm.continuous.comp (continuous_sigmaMk (i := j))).exists_lift_sigma
  have hforward (i : I) (x : X i) : H ⟨i, x⟩ = ⟨k i, f i x⟩ := congrFun (hfun i) x
  have hbackward (j : J) (y : Y j) : H.symm ⟨j, y⟩ = ⟨l j, g j y⟩ :=
    congrFun (hgun j) y
  have hleft (i : I) : l (k i) = i := by
    let x : X i := Classical.choice inferInstance
    have hx := H.symm_apply_apply ⟨i, x⟩
    rw [hforward, hbackward] at hx
    exact congrArg Sigma.fst hx
  have hright (j : J) : k (l j) = j := by
    let y : Y j := Classical.choice inferInstance
    have hy := H.apply_symm_apply ⟨j, y⟩
    rw [hbackward, hforward] at hy
    exact congrArg Sigma.fst hy
  let e : I ≃ J := ⟨k, l, hleft, hright⟩
  have hmap : Sigma.map k f = H := by
    funext z
    exact (hforward z.1 z.2).symm
  have hemb : ∀ i, IsEmbedding (f i) := by
    apply (isEmbedding_sigmaMap e.injective).mp
    change IsEmbedding (Sigma.map k f)
    rw [hmap]
    exact H.isEmbedding
  have hsurj (i : I) : Function.Surjective (f i) := by
    intro y
    obtain ⟨⟨j, x⟩, hx⟩ := H.surjective ⟨k i, y⟩
    rw [hforward] at hx
    have hji : j = i := e.injective (congrArg Sigma.fst hx)
    subst j
    exact ⟨x, sigma_mk_injective hx⟩
  let H' (i : I) : X i ≃ₜ Y (e i) :=
    (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hemb i, hsurj i⟩).homeomorph (f i)
  refine ⟨⟨e, H'⟩, ?_⟩
  apply Homeomorph.ext
  rintro ⟨i, x⟩
  exact (hforward i x).symm

/-- All homeomorphisms of dependent disjoint sums of connected spaces. -/
def sigmaEquiv [∀ i, ConnectedSpace (X i)] [∀ j, ConnectedSpace (Y j)] :
    (Σ e : I ≃ J, ∀ i, X i ≃ₜ Y (e i)) ≃ ((Σ i, X i) ≃ₜ (Σ j, Y j)) :=
  Equiv.ofBijective (fun p => sigmaHomeomorph X Y p.1 p.2)
    ⟨sigmaHomeomorph_injective X Y, sigmaHomeomorph_surjective X Y⟩

@[simp] theorem sigmaEquiv_apply [∀ i, ConnectedSpace (X i)]
    [∀ j, ConnectedSpace (Y j)] (e : I ≃ J) (h : ∀ i, X i ≃ₜ Y (e i))
    (i : I) (x : X i) : sigmaEquiv X Y ⟨e, h⟩ ⟨i, x⟩ = ⟨e i, h i x⟩ := rfl

end Wormholes.Spatial
