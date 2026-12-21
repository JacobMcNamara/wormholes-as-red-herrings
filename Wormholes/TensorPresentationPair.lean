module

public import Wormholes.TensorPresentation
public import Wormholes.ExactPairingOfSnakes
public import Wormholes.ExactPairingSnakes

/-!
# Exact pairings from geometric tensor data
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TensorPresentation

universe v u
variable {C : Type u} [Category.{v} C] (p : TensorPresentation C) {X Y : C}

@[instance_reducible] def pairing (b : p.one ⟶ p.obj Y X) (e : p.obj X Y ⟶ p.one)
    (hs : (p.right X).hom ≫ p.map (𝟙 X) b ≫ (p.assoc X Y X).inv ≫
      p.map e (𝟙 X) ≫ (p.left X).inv = 𝟙 X)
    (hd : (p.left Y).hom ≫ p.map b (𝟙 Y) ≫ (p.assoc Y X Y).hom ≫
      p.map (𝟙 Y) e ≫ (p.right Y).inv = 𝟙 Y) :
    letI := p.monoidal
    ExactPairing Y X :=
  letI := p.monoidal
  exactPairingOfSnakes (X := X) (Y := Y) b e hs hd


theorem snakeSource (q : letI := p.monoidal; ExactPairing Y X) :
    letI := p.monoidal
    (p.right X).hom ≫ p.map (𝟙 X) q.coevaluation' ≫ (p.assoc X Y X).inv ≫
      p.map q.evaluation' (𝟙 X) ≫ (p.left X).inv = 𝟙 X :=
  letI := p.monoidal
  snakeOfExactPairingSource q

theorem snakeDual (q : letI := p.monoidal; ExactPairing Y X) :
    letI := p.monoidal
    (p.left Y).hom ≫ p.map q.coevaluation' (𝟙 Y) ≫ (p.assoc Y X Y).hom ≫
      p.map (𝟙 Y) q.evaluation' ≫ (p.right Y).inv = 𝟙 Y :=
  letI := p.monoidal
  snakeOfExactPairingDual q

end Wormholes.TensorPresentation
