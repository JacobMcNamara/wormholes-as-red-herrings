module

public import Wormholes.SourceEnrichedClassifying
public import Wormholes.SourceOpenCover
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Open squares and towers for the classifying presheaf

Strict sheaf descent gives pullbacks for two-piece covers and inverse
limits for increasing countable covers. These universal properties are
proved for sheaves valued in any category, then specialized to the
simplicial classifying presheaf. Fibrancy of the diagrams is a separate
issue.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

namespace OpenLimits

variable {D : Type*} [Category* D] (K : (Spacetime.{u} smoothModel)ᵒᵖ ⥤ D)
  (S : Spacetime.{u} smoothModel) (U V : Opens S.space)

local notation "r" a:arg => K.map (Quiver.Hom.op a)
local notation "i₁" => S.openInclusion (inf_le_left : U ⊓ V ≤ U)
local notation "i₂" => S.openInclusion (inf_le_right : U ⊓ V ≤ V)

private theorem agree {W : Spacetime.{u} smoothModel} (s : PullbackCone (r i₁) (r i₂))
    (a : W ⟶ S.openPart U) (b : W ⟶ S.openPart V) (e : a ≫ S.incl U = b ≫ S.incl V) :
    s.fst ≫ r a = s.snd ≫ r b := by
  let p := S.openPart_pullback U V
  have h := congrArg (fun g => g ≫ r (p.lift a b e)) s.condition
  simpa only [Category.assoc,← K.map_comp,← op_comp,p.lift_fst,p.lift_snd] using h

set_option backward.isDefEq.respectTransparency false in
private theorem glue (hK : Presheaf.IsSheaf (Spacetime.site smoothModel) K) (h : U ⊔ V = ⊤)
    (s : PullbackCone (r i₁) (r i₂)) :
    ∃! a : s.pt ⟶ K.obj (op S), a ≫ r (S.incl U) = s.fst ∧ a ≫ r (S.incl V) = s.snd := by
  let O : Bool → Opens S.space := fun b => bif b then V else U
  let t : ∀ b, s.pt ⟶ K.obj (op (S.openPart (O b)))
    | false => s.fst
    | true => s.snd
  have hh := (Presieve.isSheafFor_arrows_iff _ _).mp
    ((hK s.pt).isSheafFor (Presieve.ofArrows _ _) (S.openCover_mem_site O h))
  have ht := hh t (by
    intro i j W a b e
    cases i <;> cases j
    · rw [(cancel_mono _).mp e]
    · exact agree K S U V s a b e
    · exact (agree K S U V s b a e.symm).symm
    · rw [(cancel_mono _).mp e])
  obtain ⟨a,ha⟩ := ht.exists
  refine ⟨a,⟨ha false,ha true⟩,fun b hb => ht.unique ?_ ha⟩
  rintro (_|_)
  · exact hb.1
  · exact hb.2

theorem binary (hK : Presheaf.IsSheaf (Spacetime.site smoothModel) K) (h : U ⊔ V = ⊤) :
    IsPullback (r (S.incl U)) (r (S.incl V)) (r i₁) (r i₂) := by
  have e : r (S.incl U) ≫ r i₁ = r (S.incl V) ≫ r i₂ := by
    rw [← K.map_comp,← K.map_comp,← op_comp,← op_comp,S.openPart_square]
  let t s := glue K S U V hK h s
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk e
    (fun s => (t s).choose) (fun s => (t s).choose_spec.1.1) (fun s => (t s).choose_spec.1.2)
    (fun s a ha hb => (t s).choose_spec.2 a ⟨ha,hb⟩))

variable (O : ℕ → Opens S.space) (hO : Monotone O)

/-- The inverse system of sections on the increasing open family. -/
def tower : ℕᵒᵖ ⥤ D where
  obj n := K.obj (op (S.openPart (O n.unop)))
  map f := r (S.openInclusion (hO (leOfHom f.unop)))
  map_id n := by
    change r (S.openInclusion (le_refl (O n.unop))) = _
    have e : S.openInclusion (le_refl (O n.unop)) = 𝟙 _ :=
      (cancel_mono (S.incl _)).mp (by simp)
    rw [e,op_id,K.map_id]
  map_comp f g := by
    rw [← K.map_comp,← op_comp]
    congr 2

def cone : Cone (tower K S O hO) where
  pt := K.obj (op S)
  π :=
    { app := fun n => r (S.incl (O n.unop))
      naturality := by
        intro m n f
        change 𝟙 _ ≫ _ = _ ≫ r (S.openInclusion (hO (leOfHom f.unop)))
        rw [Category.id_comp,← K.map_comp,← op_comp,Spacetime.openInclusion_incl] }

private theorem matching (s : Cone (tower K S O hO)) {i j : ℕ} (p : i ≤ j)
    {W : Spacetime.{u} smoothModel} (a : W ⟶ S.openPart (O i)) (b : W ⟶ S.openPart (O j))
    (e : a ≫ S.incl (O i) = b ≫ S.incl (O j)) :
    s.π.app (op i) ≫ r a = s.π.app (op j) ≫ r b := by
  have he : a ≫ S.openInclusion (hO p) = b :=
    (cancel_mono (S.incl (O j))).mp (by simpa using e)
  rw [← s.w (homOfLE p).op]
  change (_ ≫ r (S.openInclusion (hO p))) ≫ _ = _
  erw [Category.assoc,← K.map_comp,← op_comp,he]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem glueTower (hK : Presheaf.IsSheaf (Spacetime.site smoothModel) K)
    (h : ∀ x : S.space, ∃ i, x ∈ O i) (s : Cone (tower K S O hO)) :
    ∃! a : s.pt ⟶ K.obj (op S), ∀ i, a ≫ r (S.incl (O i)) = s.π.app (op i) := by
  have hh := (Presieve.isSheafFor_arrows_iff _ _).mp
    ((hK s.pt).isSheafFor (Presieve.ofArrows _ _) ((S.openFamily_mem_site_iff O).mpr h))
  apply hh (fun i => s.π.app (op i))
  intro i j W a b e
  rcases le_total i j with p | p
  · exact matching K S O hO s p a b e
  · exact (matching K S O hO s p b a e.symm).symm

/-- Increasing covers give genuine inverse limits in the target category. -/
def isLimit (hK : Presheaf.IsSheaf (Spacetime.site smoothModel) K)
    (h : ∀ x : S.space, ∃ i, x ∈ O i) : IsLimit (cone K S O hO) where
  lift s := (glueTower K S O hO hK h s).choose
  fac s n := (glueTower K S O hO hK h s).choose_spec.1 n.unop
  uniq s a ha := (glueTower K S O hO hK h s).choose_spec.2 a (fun i => ha (op i))

end OpenLimits

namespace SmoothPresentation

variable (A : SmoothPresentation.{u,v,h,v',u'} smoothModel)

theorem classifying_isSheaf : Presheaf.IsSheaf (Spacetime.site smoothModel) A.diagram.classifying := by
  rw [Presheaf.isSheaf_iff_isLimit]
  intro S Q hQ
  refine ⟨evaluationJointlyReflectsLimits _ fun n => ?_⟩
  exact ((Presheaf.isSheaf_iff_isLimit _ _).mp (A.classifying_level_isSheaf n) Q hQ).some

end SmoothPresentation
end Wormholes.Source
