module

public import Wormholes.DiagramSlices
public import Wormholes.DiagramProjection
public import Wormholes.TraceTransfer

/-!
# Simultaneous positivity for rectangular projections

Each block is projected using only the two labels that index it.
The star algebra of the finite direct sum identifies the resulting
matrix with a single positive trace density. In particular, repeating
a label in the indexing list needs no special treatment.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]

namespace MatrixDiagrams

variable (diagrams : MatrixDiagrams E C)

/-- The first matrix of the trace projection, as a linear map. -/
def transfer (i j : I) : Matrix (C i) (C j) ℂ →ₗ[ℂ] Matrix (E i) (E j) ℂ where
  toFun M := (diagrams.project i j M).val.1
  map_add' X Y := by rw [map_add]; rfl
  map_smul' c X := by rw [map_smul]; rfl

theorem transfer_pair (i j : I) (d : MatrixPair E C i j) (hd : d ∈ diagrams.hom i j) :
    diagrams.transfer i j d.2 = d.1 :=
  congrArg Prod.fst (diagrams.project_pair i j d hd)

variable [Fintype I]

/-- Positivity on the entire direct sum, with independently defined projections. -/
theorem transfer_positive (M : Total C) (hm : M.PosSemidef) :
    (unslice (fun i j => diagrams.transfer i j (slice M i j))).PosSemidef := by
  obtain ⟨A,φ,hφ⟩ := diagrams.graph
  obtain ⟨X,hx,ht⟩ := TraceDensity.positive_transfer A φ M hm
  have hb : (X.val,φ X) ∈ diagrams.blocks := (hφ _ _).mpr ⟨X.property,rfl⟩
  have hp : ∀ a b, (a,b) ∈ diagrams.blocks → (X.val * a).trace = (M * b).trace := by
    intro a b hab
    obtain ⟨ha,rfl⟩ := (hφ a b).mp hab
    exact ht ⟨a,ha⟩
  suffices he : unslice (fun i j => diagrams.transfer i j (slice M i j)) = X.val by rwa [he]
  apply slice_ext
  intro i j
  have he := diagrams.ext_trace _ _ (diagrams.project i j (slice M i j)).property (hb i j)
    (fun d hd => (diagrams.project_trace i j (slice M i j) d hd).trans
      (diagrams.slice_trace X.val M hp i j d hd).symm)
  exact congrArg Prod.fst he

omit [Fintype I] in
theorem transfer_restrict (f : J → I) (a b : J) (M : Matrix (C (f a)) (C (f b)) ℂ) :
    (diagrams.restrict f).transfer a b M = diagrams.transfer (f a) (f b) M := by
  have he := diagrams.ext_trace (i := f a) (j := f b) _ _
    ((diagrams.restrict f).project a b M).property (diagrams.project (f a) (f b) M).property
    (fun d hd => ((diagrams.restrict f).project_trace a b M d hd).trans
      (diagrams.project_trace (f a) (f b) M d hd).symm)
  exact congrArg Prod.fst he

omit [Fintype I] in
theorem transfer_positive_list [Fintype J] (f : J → I)
    (M : Total (fun a => C (f a))) (hm : M.PosSemidef) :
    (unslice (V := fun a => E (f a))
      (fun a b => diagrams.transfer (f a) (f b) (slice M a b))).PosSemidef := by
  have hp := (diagrams.restrict f).transfer_positive M hm
  simp only [diagrams.transfer_restrict] at hp
  exact hp

end MatrixDiagrams
end Wormholes
