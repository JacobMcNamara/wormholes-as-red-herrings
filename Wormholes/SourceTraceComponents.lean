module

public import Wormholes.SpatialBoundaryInduction
public import Wormholes.SpatialOutwardBordismOps
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.Monoid

/-!
# The trace of a cylinder on a disjoint union

A simultaneous change of boundary identifications cancels at the two cuts
of S¹_β × B into half-cylinders. Thus reindexing the component cylinders suffices to
factor their ordinary trace in the monoid of closed bordisms. The empty
factor is forced by cutting a collar from the unit closed bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BordismGluing

open CategoryTheory Set
universe w u v i j c

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B U V : Boundary.{w} Component} {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation :
    RegionConjugation boundaryFunctor (Boundary.map hermitianData.bar)}
  {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]
  (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
    (K : gluing.bordisms.Cylinders)

/-- Reindexing a finite family of connected spatial manifolds changes
the two boundary identifications of the cylinder by the same
permutation. This condition says nothing about the translations
chosen on distinct isomorphic objects. -/
def ReindexesCylinders : Prop :=
  ∀ {A B : Boundary.{w} Component} (e : A.Index ≃ B.Index),
    (∀ i, A.piece i = B.piece (e i)) → ∀ (t : ℝ) (ht : 0 < t),
      ∃ u : A ⟶ B, change hermitianData u u (K.atTime A t ht) = K.atTime B t ht

/-- The ordinary trace, with the twist on the outgoing boundary. -/
def thermalTrace (A : Boundary.{w} Component) (t : ℝ) : Closed := gluing.bordisms.bordismTrace (K.cyl A t)

/-- Changing the two intermediate identifications preserves the ordinary trace. -/
theorem trace_compose_change (u : A ⟶ B) (v : U ⟶ V)
    (f : BordismIsoClass boundaryFunctor hermitianData A U) (g : BordismIsoClass boundaryFunctor hermitianData
      U A) :
    gluing.ordinaryTrace (gluing.compose (change hermitianData v u g) (change hermitianData u v f)) =
      gluing.ordinaryTrace (gluing.compose g f) := by
  rw [← incoming_outgoing hermitianData v u, ← outgoing_incoming hermitianData u v, gluing.comp_relabel,
    gluing.ordinaryTrace_cyclic,
    gluing.comp_relabel, gluing.ordinaryTrace_cyclic]

variable {t : ℝ}

theorem thermalTrace_sum (A B : Boundary.{w} Component) (ht : 0 < t) :
    gluing.thermalTrace K (A.sum B) t = gluing.thermalTrace K A t * gluing.thermalTrace K B t := by
  change gluing.bordisms.bordismTrace (K.cyl (gluing.bordisms.disj A B) t) = _
  rw [K.cyl_pos _ _ ht, K.union, gluing.bordisms.bordismTrace_pair]
  simp only [thermalTrace, K.cyl_pos _ _ ht]

variable (hr : gluing.ReindexesCylinders K)
include hr in
theorem thermalTrace_reindex (e : A.Index ≃ B.Index)
    (he : ∀ i, A.piece i = B.piece (e i)) (ht : 0 < t) :
    gluing.thermalTrace K A t = gluing.thermalTrace K B t := by
  obtain ⟨u, hu⟩ := hr e he (t / 2) (half_pos ht)
  have split (X : Boundary.{w} Component) : K.cyl X t =
      gluing.compose (K.atTime X _ (half_pos ht)) (K.atTime X _ (half_pos ht)) := by
    exact (congrArg (K.cyl X) (add_halves t).symm).trans
      ((K.cyl_pos X _ (add_pos (half_pos ht) (half_pos ht))).trans
        (K.append X _ _ (half_pos ht) (half_pos ht)))
  unfold thermalTrace
  rw [split, split, ← hu]
  exact (gluing.trace_compose_change u u _ _).symm

local notation "emptyBoundary" => Boundary.empty Component

private theorem thermalTrace_empty_add {s : ℝ} (hs : 0 < s) (ht : 0 < t) :
    gluing.thermalTrace K (emptyBoundary) (s+t) = gluing.thermalTrace K (emptyBoundary) s * gluing.thermalTrace
      K (emptyBoundary) t := by
  unfold thermalTrace
  rw [K.cyl_pos _ _ (add_pos hs ht), K.cyl_pos _ _ hs, K.cyl_pos _ _ ht, K.append _ _ _ hs ht]
  exact (gluing.ordinaryTrace_empty _).trans ((gluing.closed_compose _ _).trans
    (congrArg₂ (· * ·) (gluing.ordinaryTrace_empty _).symm (gluing.ordinaryTrace_empty _).symm))

/-- For t > 0 the trace of C_∅(t) is invertible under disjoint union.
Cutting the unit gives this for some s > 0. For ns > t use the
semigroup law to split C_∅(ns) at t. -/
theorem thermalTrace_empty_isUnit (ht : 0 < t) :
    IsUnit (gluing.thermalTrace K (emptyBoundary) t) := by
  obtain ⟨s, hs, g, hg⟩ := K.cut (gluing.bordisms.closed.symm 1)
  have h : IsUnit (gluing.thermalTrace K (emptyBoundary) s) := by
    apply IsUnit.of_mul_eq_one (gluing.closed g)
    unfold thermalTrace
    rw [K.cyl_pos _ _ hs]
    exact (congrArg (· * gluing.closed g) (gluing.ordinaryTrace_empty _)).trans
      ((gluing.closed_compose _ _).symm.trans ((congrArg gluing.closed hg).trans
        (gluing.closed.apply_symm_apply 1)))
  have many (n : ℕ) : IsUnit (gluing.thermalTrace K (emptyBoundary) (n • s + s)) := by
    induction n with
    | zero => simpa only [zero_smul, zero_add] using h
    | succ n ih =>
      rw [succ_nsmul, gluing.thermalTrace_empty_add K (add_pos_of_nonneg_of_pos
        (nsmul_nonneg hs.le n) hs) hs]
      exact ih.mul h
  obtain ⟨n, hn⟩ := exists_lt_nsmul hs t
  have hlt : t < n • s + s := hn.trans (lt_add_of_pos_right _ hs)
  have hn' := many n
  rw [← add_sub_cancel t (n • s + s), gluing.thermalTrace_empty_add K ht (sub_pos.mpr hlt)] at hn'
  exact isUnit_of_mul_isUnit_left hn'

include hr in
/-- The trace of the cylinder on ∅ is the empty manifold. The proof
requires no cancellation for disjoint union. -/
theorem thermalTrace_empty (ht : 0 < t) : gluing.thermalTrace K (emptyBoundary) t = 1 := by
  let _ : IsEmpty (Boundary.empty.{w} Component).Index := inferInstanceAs (IsEmpty PEmpty)
  let _ : IsEmpty ((Boundary.empty.{w} Component).sum (emptyBoundary)).Index :=
    inferInstanceAs (IsEmpty ((Boundary.empty.{w} Component).Index ⊕ (Boundary.empty.{w} Component).Index))
  apply (IsIdempotentElem.iff_eq_one_of_isUnit (gluing.thermalTrace_empty_isUnit K ht)).mp
  exact (gluing.thermalTrace_sum K (emptyBoundary) (emptyBoundary) ht).symm.trans
    (gluing.thermalTrace_reindex K hr (Equiv.equivOfIsEmpty _ _) (fun i => isEmptyElim i) ht)

include hr in
theorem thermalTrace_splitPiece (A : Boundary.{w} Component) (i : A.Index) (ht : 0 < t) :
    gluing.thermalTrace K A t = gluing.thermalTrace K (Boundary.singleton (A.piece i)) t *
      gluing.thermalTrace K (A.erasePiece i) t := by
  let S := (Boundary.singleton.{w} (A.piece i)).sum (A.erasePiece i)
  have he : ∀ j : S.Index, S.piece j = A.piece ((A.splitPiece i).indexEquiv j) := by
    intro j
    cases j <;> rfl
  exact (gluing.thermalTrace_reindex K hr (A := S) (B := A) _ he ht).symm.trans
    (gluing.thermalTrace_sum K _ _ ht)

include hr in
/-- The product is independent of an ordering of the finite boundary. -/
theorem thermalTrace_prod (A : Boundary.{w} Component) [Fintype A.Index] (ht : 0 < t) :
    gluing.thermalTrace K A t =
      ∏ i : A.Index, gluing.thermalTrace K (Boundary.singleton (A.piece i)) t := by
  classical
  generalize hn : Nat.card A.Index = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases isEmpty_or_nonempty A.Index with h | h
    · let _ : IsEmpty (Boundary.empty.{w} Component).Index := inferInstanceAs (IsEmpty PEmpty)
      rw [gluing.thermalTrace_reindex K hr (A := A) (B := emptyBoundary) (Equiv.equivOfIsEmpty _ _)
        (fun j => isEmptyElim j) ht, gluing.thermalTrace_empty K hr ht, Fintype.prod_empty]
    · obtain ⟨i⟩ := h
      let _ := Fintype.ofFinite (A.erasePiece i).Index
      rw [gluing.thermalTrace_splitPiece K hr A i ht,
        ih _ ((A.card_erasePiece_lt i).trans_eq hn) (A.erasePiece i) rfl]
      let e : PUnit.{w+1} ⊕ (A.erasePiece i).Index ≃ A.Index := (A.splitPiece i).indexEquiv
      rw [← e.prod_comp (fun j => gluing.thermalTrace K (Boundary.singleton (A.piece j)) t),
        Fintype.prod_sum_type]
      conv_rhs => lhs; rw [Fintype.prod_unique]
      rfl

include hr in
/-- This scalar version needs no topology on closed bordisms. -/
theorem continuousOn_thermalTrace_map {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] (f : Closed →* M)
    (h : ∀ X : Component, ContinuousOn (fun s => f (gluing.thermalTrace K (Boundary.singleton X) s)) (Ioi 0))
    (A : Boundary.{w} Component) :
    ContinuousOn (fun s => f (gluing.thermalTrace K A s)) (Ioi 0) := by
  let _ := Fintype.ofFinite A.Index
  apply (continuousOn_finsetProd (f := fun i s =>
    f (gluing.thermalTrace K (Boundary.singleton (A.piece i)) s)) Finset.univ
    (fun i _ => h (A.piece i))).congr
  intro s hs
  dsimp only
  rw [gluing.thermalTrace_prod K hr A hs, map_prod]

include hr in
/-- If disjoint union is continuous, only the connected trace classes
need to be checked for continuity. -/
theorem thermal_iff_singletons [TopologicalSpace Closed] [ContinuousMul Closed] :
    K.Thermal ↔ ∀ X : Component, ContinuousOn
      (gluing.thermalTrace K (Boundary.singleton X)) (Ioi 0) :=
  ⟨fun h X => h (Boundary.singleton X),
    fun h => gluing.continuousOn_thermalTrace_map K hr (MonoidHom.id Closed) h⟩

end Wormholes.Spatial.Germ.Outward.BordismGluing
