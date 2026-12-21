module

public import UnitaryDuality.TensorPairing

/-!
# Nested coevaluations

Insert the inner coevaluation without interchanging the dual factors. Inserting
two coevaluations successively agrees with inserting their nested composite after
the indicated reassociation.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace UnitaryDuality

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable {A B D E A' B' D' E' : C}

/-- Insert a coevaluation between two tensor factors and group each leg with its neighbor. -/
def insertInnerCoev (A B : C) (c : 𝟙_ C ⟶ D ⊗ E) :
    A ⊗ B ⟶ (A ⊗ D) ⊗ (E ⊗ B) :=
  ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A D E).inv) ▷ B ≫ (α_ (A ⊗ D) E B).hom

/-- Maps on the outside factors pass through the insertion, while those
on the two inside factors compose with the inserted coevaluation. -/
theorem insertInnerCoev_naturality (c : 𝟙_ C ⟶ D ⊗ E)
    (a : A ⟶ A') (d : D ⟶ D') (e : E ⟶ E') (b : B ⟶ B') :
    insertInnerCoev A B c ≫ ((a ⊗ₘ d) ⊗ₘ (e ⊗ₘ b)) =
      (a ⊗ₘ b) ≫ insertInnerCoev A' B' (c ≫ (d ⊗ₘ e)) := by
  have h : ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A D E).inv) ≫ ((a ⊗ₘ d) ⊗ₘ e) =
      a ≫ (ρ_ A').inv ≫ A' ◁ (c ≫ (d ⊗ₘ e)) ≫ (α_ A' D' E').inv := by
    rw [Category.assoc, Category.assoc, ← associator_inv_naturality,
      whiskerLeft_comp_tensorHom_assoc, rightUnitor_inv_naturality_assoc,
      ← tensorHom_def_assoc]
  rw [insertInnerCoev, insertInnerCoev, Category.assoc, ← associator_naturality,
    whiskerRight_comp_tensorHom_assoc, h, tensorHom_comp_whiskerRight_assoc]

/-- The tensor pairing inserts the second coevaluation into the first one. -/
theorem tensorPairing_coev_insert (p : ExactPairing A B) (q : ExactPairing D E) :
    (@ExactPairing.tensor C _ _ A D B E p q).coevaluation' =
      p.coevaluation' ≫ insertInnerCoev A B q.coevaluation' := by
  rw [tensorPairing_coev]
  simp only [insertInnerCoev, comp_whiskerRight, id_tensorHom, tensorHom_id, Category.assoc]

end

variable {D E F innerRight : C}

/-- Nested insertions agree with inserting the composite coevaluation, up to
the associators on the original and dual factors. -/
theorem insertInnerCoev_assoc (A B : C) (c : 𝟙_ C ⟶ D ⊗ E) (d : 𝟙_ C ⟶ F ⊗ innerRight) :
    insertInnerCoev A B c ≫ insertInnerCoev (A ⊗ D) (E ⊗ B) d =
      insertInnerCoev A B (c ≫ insertInnerCoev D E d) ≫
        ((α_ A D F).inv ⊗ₘ (α_ innerRight E B).hom) := by
  unfold insertInnerCoev
  monoidal

end UnitaryDuality
