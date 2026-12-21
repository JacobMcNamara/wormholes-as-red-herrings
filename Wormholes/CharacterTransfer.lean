module

public import Wormholes.CharacterDiagrams
public import Wormholes.DiagramKernel
public import Wormholes.TransferActions

/-!
# Transfer between two representations having the same character

The comparison preserves the trace, maps every group matrix to
the corresponding group matrix, and preserves positivity on all
finite amplifications.
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical ComplexOrder

namespace Wormholes.CommonCharacter

variable {G E C : Type*} [Group G] [Fintype E] [Fintype C]
  {L : G → Matrix E E ℂ} {R : G → Matrix C C ℂ} (h : CommonCharacter L R)

def transfer (h : CommonCharacter L R) : Matrix C C ℂ →ₗ[ℂ] Matrix E E ℂ :=
  h.diagrams.transfer () ()

theorem transfer_apply (g : G) : h.transfer (R g) = L g :=
  h.diagrams.transfer_pair () () (L g,R g) (h.member g)

theorem transfer_trace (M : Matrix C C ℂ) : (h.transfer M).trace = M.trace := by
  have he := h.diagrams.project_trace () () M (1,1) (h.diagrams.identity ())
  change (h.transfer M * 1).trace = (M * 1).trace at he
  rwa [Matrix.mul_one, Matrix.mul_one] at he

theorem transfer_unit : h.transfer 1 = 1 := by
  simpa only [h.one_left, h.one_right] using h.transfer_apply 1

theorem transfer_left (g : G) (M : Matrix C C ℂ) :
    h.transfer (R g * M) = L g * h.transfer M :=
  h.diagrams.transfer_mul_left (k := ()) (L g,R g) (h.member g) M

theorem transfer_right (g : G) (M : Matrix C C ℂ) :
    h.transfer (M * R g) = h.transfer M * L g :=
  h.diagrams.transfer_mul_right (i := ()) M (L g,R g) (h.member g)

theorem transfer_star (M : Matrix C C ℂ) : h.transfer Mᴴ = (h.transfer M)ᴴ :=
  h.diagrams.project_adjoint (i := ()) (j := ()) M

theorem transfer_positive {J : Type*} [Fintype J] (M : Matrix (Σ _ : J, C) (Σ _ : J, C) ℂ)
    (hm : M.PosSemidef) :
    (unslice (V := fun _ : J => E) (fun i j => h.transfer (slice M i j))).PosSemidef :=
  h.diagrams.transfer_positive_list (fun _ : J => ()) M hm

end Wormholes.CommonCharacter
