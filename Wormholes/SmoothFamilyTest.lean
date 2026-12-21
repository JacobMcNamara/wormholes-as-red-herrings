module

public import Wormholes.SmoothFamilyHomotopy

/-!
# Closed path lifts vary locally constantly in arbitrary parameter spaces
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

variable {T E : Type*} [TopologicalSpace T] [TopologicalSpace E] {p : E → T × M}
    (hp : IsCoveringMap p)

namespace Family

/-- All possible lifts of a fixed base point as the parameter varies. -/
abbrev Starts (p : E → T × M) (x : M) := {z : E // (p z).2 = x}

def param (p : E → T × M) (x : M) (z : Starts p x) := (p z.val).1

include hp in
theorem param_quotient (hs : Function.Surjective p) (x : M) : IsQuotientMap (param p x) := by
  have hc : Continuous (param p x) :=
    (hp.continuous.comp continuous_subtype_val).fst
  have he : Function.Surjective (param p x) := by
    intro t
    obtain ⟨e,he⟩ := hs (t,x)
    exact ⟨⟨e,congrArg Prod.snd he⟩,congrArg Prod.fst he⟩
  have ho : IsOpenMap (param p x) := by
    intro S hS
    obtain ⟨U,hU,hu⟩ := (isOpen_induced_iff : IsOpen S ↔ _).mp hS
    have ha : param p x '' S = (fun t => (t,x)) ⁻¹' (p '' U) := by
      rw [← hu]
      ext t
      constructor
      · rintro ⟨e,he',rfl⟩
        exact ⟨e.val,he',Prod.ext rfl e.property⟩
      · rintro ⟨e,he',ht⟩
        exact ⟨⟨e,congrArg Prod.snd ht⟩,he',congrArg Prod.fst ht⟩
    rw [ha]
    exact (hp.isOpenMap _ hU).preimage (continuous_id.prodMk continuous_const)
  exact ho.isQuotientMap hc he

include hp in
theorem clopen_test (hs : Function.Surjective p) {x : M} (γ : Path x x) (J : Set T)
    (h : ∀ (t : T) (s : E) (_ : p s = (t,x)) (Γ : C(unitInterval,E)),
      Γ 0 = s → (∀ u, p (Γ u) = (t,γ u)) → (t ∈ J ↔ Γ 1 = s)) :
    IsClopen J := by
  let A := Starts p x
  let H : C(unitInterval × A,T × M) :=
    ⟨fun z => (param p x z.2,γ z.1),
      ((hp.continuous.comp (continuous_subtype_val.comp continuous_snd)).fst).prodMk
        (γ.continuous.comp continuous_fst)⟩
  let i : C(A,E) := ⟨Subtype.val,continuous_subtype_val⟩
  have h₀ (a : A) : H (0,a) = p (i a) :=
    Prod.ext rfl (γ.source.trans a.property.symm)
  let F := hp.liftHomotopy H i h₀
  let r : C(A,E) := ⟨fun a => F (1,a),F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have eq (a : A) (u : unitInterval) : p (F (u,a)) = (param p x a,γ u) :=
    congrFun (hp.liftHomotopy_lifts H i h₀) (u,a)
  have he : p ∘ r = p ∘ i :=
    funext fun a => (eq a 1).trans (Prod.ext rfl (γ.target.trans a.property.symm))
  have ht : param p x ⁻¹' J = {a | r a = i a} := by
    ext a
    exact h _ _ (Prod.ext rfl a.property)
      ⟨fun u => F (u,a),F.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (hp.liftHomotopy_zero H i h₀ a) (eq a)
  have hq := (param_quotient hp hs x).isCoinducing
  constructor
  · rw [← hq.isClosed_preimage,ht]
    exact hp.isSeparatedMap.isClosed_eqLocus r.continuous i.continuous he
  · rw [← hq.isOpen_preimage,ht]
    exact hp.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus r.continuous i.continuous he

end Family

end Wormholes.SmoothOne
