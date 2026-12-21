module

public import Wormholes.SimpleTarget
public import Wormholes.DiagramKernel

/-!
# Transfer of contractions between different indices
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

variable {I : Type*} {E C : Option I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  {J K : I → Type*} [∀ i, Group (J i)]
  (L : ∀ i, J i → Matrix (E (some i)) (E (some i)) ℂ)
  (R : ∀ i, J i → Matrix (C (some i)) (C (some i)) ℂ)
  (M : ∀ i, K i → Matrix (E none) (E (some i)) ℂ)
  (N : ∀ i, K i → Matrix (C none) (C (some i)) ℂ)

namespace SimpleTarget

variable {L R M N} (H : SimpleTarget L R M N)

theorem transfer_map (i) (k : K i) :
    H.diagrams.transfer none (some i) (N i k) = M i k :=
  H.diagrams.transfer_pair none (some i) (M i k,N i k) (H.map_mem i k)

theorem transfer_act (i) (g : J i) :
    H.diagrams.transfer (some i) (some i) (R i g) = L i g :=
  H.diagrams.transfer_pair (some i) (some i) (L i g,R i g) (H.act_mem i g)

theorem transfer_cross (i j) (k : K i) (l : K j) :
    H.diagrams.transfer (some i) (some j) ((N i k)ᴴ * N j l) = (M i k)ᴴ * M j l :=
  H.diagrams.transfer_pair (some i) (some j) ((M i k)ᴴ * M j l, (N i k)ᴴ * N j l)
    (H.diagrams.comp ((M i k)ᴴ,(N i k)ᴴ) (M j l,N j l)
      (H.diagrams.dagger (M i k,N i k) (H.map_mem i k)) (H.map_mem j l))

end SimpleTarget
end Wormholes
