module

public import Wormholes.SourceStack
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Gluing squares at both levels

Both levels have the extension property. Uniqueness of comparison
arrows is confined to the ordinary stack case, or proved separately
by a disjointness argument.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.DescentLevel

open CategoryTheory

universe u v
variable {C : Type u} [Category.{v} C] {S X Y T S' X' Y' T' W : C}

abbrev Square (descentLevel : DescentLevel) (f : S ⟶ X) (g : S ⟶ Y) (i : X ⟶ T) (j : Y ⟶ T) : Prop :=
  match descentLevel with
  | .ordinary => IsPushout f g i j
  | .homotopy => WeakPushout f g i j

namespace Square

variable {descentLevel : DescentLevel} {f : S ⟶ X} {g : S ⟶ Y} {i : X ⟶ T} {j : Y ⟶ T}

theorem of_isPushout (h : IsPushout f g i j) : Square descentLevel f g i j := by
  cases descentLevel
  · exact h
  · exact WeakPushout.of_isPushout h

theorem weak (h : Square descentLevel f g i j) : WeakPushout f g i j := by
  cases descentLevel
  · exact WeakPushout.of_isPushout h
  · exact h

theorem commutes (h : Square descentLevel f g i j) : f ≫ i = g ≫ j := h.weak.commutes

theorem exists_desc (h : Square descentLevel f g i j) (u : X ⟶ W) (v : Y ⟶ W) (e : f ≫ u = g ≫ v) :
    ∃ m : T ⟶ W, i ≫ m = u ∧ j ≫ m = v := h.weak.exists_desc u v e

theorem hom_ext (h : Square .ordinary f g i j) {a b : T ⟶ W} (x : i ≫ a = i ≫ b)
    (y : j ≫ a = j ≫ b) : a = b := IsPushout.hom_ext h x y

variable {f' : S' ⟶ X'} {g' : S' ⟶ Y'} {i' : X' ⟶ T'} {j' : Y' ⟶ T'}

theorem of_iso (h : Square descentLevel f g i j)
    (a : S ≅ S') (b : X ≅ X') (c : Y ≅ Y') (d : T ≅ T')
    (hf : f ≫ b.hom = a.hom ≫ f') (hg : g ≫ c.hom = a.hom ≫ g')
    (hi : i ≫ d.hom = b.hom ≫ i') (hj : j ≫ d.hom = c.hom ≫ j') :
    Square descentLevel f' g' i' j' := by
  cases descentLevel
  · exact IsPushout.of_iso h a b c d hf hg hi hj
  have hw : WeakPushout f g i j := h
  refine ⟨?_,?_⟩
  · apply (cancel_epi a.hom).mp
    rw [← Category.assoc,← hf,Category.assoc,← hi,← Category.assoc,hw.commutes,Category.assoc,hj,
      ← Category.assoc g,hg,Category.assoc]
  · intro R u v e
    obtain ⟨m,hm,hn⟩ := hw.exists_desc (b.hom ≫ u) (c.hom ≫ v) (by
      rw [← Category.assoc,hf,Category.assoc,e,← Category.assoc,← hg,Category.assoc])
    refine ⟨d.inv ≫ m,?_,?_⟩
    · apply (cancel_epi b.hom).mp
      rw [← Category.assoc,← hi,Category.assoc,Iso.hom_inv_id_assoc,hm]
    · apply (cancel_epi c.hom).mp
      rw [← Category.assoc,← hj,Category.assoc,Iso.hom_inv_id_assoc,hn]

theorem of_iso' (h : Square descentLevel f g i j)
    (a : S' ≅ S) (b : X' ≅ X) (c : Y' ≅ Y) (d : T' ≅ T)
    (hf : a.hom ≫ f = f' ≫ b.hom) (hg : a.hom ≫ g = g' ≫ c.hom)
    (hi : b.hom ≫ i = i' ≫ d.hom) (hj : c.hom ≫ j = j' ≫ d.hom) :
    Square descentLevel f' g' i' j' := by
  apply h.of_iso a.symm b.symm c.symm d.symm
  · rw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,hf,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · rw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,hg,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · rw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,hi,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · rw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,hj,
      Category.assoc,Iso.hom_inv_id,Category.comp_id]

end Square

end Wormholes.Source.DescentLevel
