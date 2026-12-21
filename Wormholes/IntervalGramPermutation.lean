module

public import Wormholes.IntervalPermutationSign
public import Wormholes.IntervalGramPair

/-!
# Changing one output boundary in a reflection pairing
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
variable {ι : Type*} [Finite α]

def permLeft (ι : Type*) (σ : Equiv.Perm α) :
    Signed ((ι ⊕ α) ⊕ (α ⊕ ι)) ((ι ⊕ α) ⊕ (α ⊕ ι)) :=
  Signed.pair (Signed.pair (Signed.ident ι) (Signed.withPositiveSigns σ)) (Signed.ident (α ⊕ ι))

omit [Finite α] in
theorem permLeft_seam (ι : Type*) (σ : Equiv.Perm α) (x : α) :
    (permSeam ι σ x).transport (permLeft ι σ) = middle ι ι (σ x) := by
  apply SignedEndpointPair.ext <;> rfl

theorem permLeft_joins (ι : Type*) (σ : Equiv.Perm α) :
    (permJoins ι σ).image (fun s => s.transport (permLeft ι σ)) = joins ι α ι := by
  ext s
  simp only [permJoins, joins, Finset.image_image, Function.comp_apply, Finset.mem_image,
    mem_points, true_and,permLeft_seam]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨σ x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨σ.symm x, by rw [Equiv.apply_symm_apply]⟩

theorem gram_perm (f g : IntervalBordism ι α) (σ : Equiv.Perm α) :
    gram f (post (Signed.withPositiveSigns σ) g) =
      ((g.sum f.dag).gluingData.glue (permJoins ι σ)).closed.partitionSign := by
  have he := IntervalGluingData.transport_glue _ _ (permLeft ι σ) (perm_ready (g.sum f.dag) σ)
  rw [permLeft_joins,sum_gluingData,permLeft,IntervalGluingData.transport_pair,IntervalGluingData.transport_ident] at he
  rw [gram_glue,post,transport_gluingData,← he,IntervalGluingData.transport_closed]
  rfl

theorem gram_multiplier (ι : Type*) [IsEmpty ι] (σ : Equiv.Perm α) :
    ∃ k : ℤ, ∀ f g : IntervalBordism ι α, gram f (post (Signed.withPositiveSigns σ) g) = k * gram f g := by
  obtain ⟨k,hk⟩ := perm_multiplier ι σ
  refine ⟨k,fun f g => ?_⟩
  rw [gram_perm, gram_glue]
  exact hk (g.sum f.dag)

end IntervalDiagram

end Wormholes.PinPair
