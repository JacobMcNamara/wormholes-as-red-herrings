module

public import Wormholes.SourcePieces

/-!
# Finite coproducts of compact regions, with the empty case
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W D B : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

open Set
universe w
variable {ι κ : Type w} {F : ι → sources.GermRep}

namespace Pieces

def single (D : PUnit.{w+1} → sources.GermRep) (h : IsCompact (D PUnit.unit).carrier) :
    Pieces D where
  apex := D PUnit.unit
  compact := h
  compact_piece _ := h
  leg _ := 𝟙 _
  cover x := ⟨PUnit.unit,x,point_id x⟩
  inj _ := by intro x y e; simpa only [point_id] using e
  index _ _ _ := rfl
  universal f := ⟨f PUnit.unit,fun _ => Category.id_comp _,
    fun m hm => (Category.id_comp m).symm.trans (hm PUnit.unit)⟩

def pair (D : ι ⊕ κ → sources.GermRep) (q : Pieces (fun i => D (.inl i)))
    (r : Pieces (fun i => D (.inr i))) : Pieces D := by
  let p := germSumCone q.compact r.compact
  let Z := sum q.apex r.apex
  let l : ∀ j, germOf (D j) ⟶ germOf Z
    | .inl i => q.leg i ≫ p.leftMap
    | .inr i => r.leg i ≫ p.rightMap
  have hl := germSumCone_left_injective q.compact r.compact
  have hr := germSumCone_right_injective q.compact r.compact
  have hd := germSumCone_disjoint q.compact r.compact
  refine ⟨Z,sum_compact q.compact r.compact,(fun i => by cases i with | inl j => exact q.compact_piece j | inr j => exact r.compact_piece j),
    l,?_,?_,?_,?_⟩
  · intro x
    rcases germSumCone_cover q.compact r.compact x with ⟨y,rfl⟩|⟨y,rfl⟩
    · obtain ⟨i,z,rfl⟩ := q.cover y
      exact ⟨.inl i,z,point_comp (Z := Z) (q.leg i) p.leftMap z⟩
    · obtain ⟨i,z,rfl⟩ := r.cover y
      exact ⟨.inr i,z,point_comp (Z := Z) (r.leg i) p.rightMap z⟩
  · rintro (i|i) x y e
    · erw [show l (.inl i) = q.leg i ≫ p.leftMap from rfl,point_comp (q.leg i),
        point_comp (q.leg i)] at e
      exact q.inj i (hl e)
    · erw [show l (.inr i) = r.leg i ≫ p.rightMap from rfl,point_comp (r.leg i),
        point_comp (r.leg i)] at e
      exact r.inj i (hr e)
  · rintro (i|i) (j|j) x y e <;> dsimp only [l] at e
    · erw [point_comp (q.leg i),point_comp (q.leg j)] at e
      exact congrArg Sum.inl (q.index x y (hl e))
    · erw [point_comp (q.leg i),point_comp (r.leg j)] at e
      exact (disjoint_left.mp hd ⟨_,e⟩ ⟨_,rfl⟩).elim
    · erw [point_comp (r.leg i),point_comp (q.leg j)] at e
      exact (disjoint_left.mp hd ⟨_,rfl⟩ ⟨_,e⟩).elim
    · erw [point_comp (r.leg i),point_comp (r.leg j)] at e
      exact congrArg Sum.inr (r.index x y (hr e))
  · intro T f
    obtain ⟨a,ha,_⟩ := q.universal fun i => f (.inl i)
    obtain ⟨b,hb,_⟩ := r.universal fun i => f (.inr i)
    obtain ⟨m,⟨hm,hn⟩,_⟩ := p.universal a b
    refine ⟨m,?_,?_⟩
    · rintro (i|i)
      · change (q.leg i ≫ p.leftMap) ≫ m = _
        rw [Category.assoc,hm,ha]
      · change (r.leg i ≫ p.rightMap) ≫ m = _
        rw [Category.assoc,hn,hb]
    · intro g hg
      apply p.ext
      · apply q.ext
        intro i
        erw [hm,ha,← Category.assoc]
        exact hg (.inl i)
      · apply r.ext
        intro i
        erw [hn,hb,← Category.assoc]
        exact hg (.inr i)

end Pieces

theorem pieces_exists (F : ι → sources.GermRep) [Finite ι]
    (h : ∀ i, IsCompact (F i).carrier) : Nonempty (Pieces F) := by
  refine Finite.induction_empty_option (P := fun α => ∀ D : α → sources.GermRep,
    (∀ i, IsCompact (D i).carrier) → Nonempty (Pieces D)) ?_ ?_ ?_ ι F h
  · intro α β e k D hd
    exact ⟨Pieces.reindex D e (k _ (fun i => hd (e i))).some⟩
  · exact fun D _ => ⟨Pieces.ofEmpty D⟩
  · intro α _ k D hd
    let e := (Equiv.optionEquivSumPUnit.{w} α).symm
    exact ⟨Pieces.reindex D e (Pieces.pair (D ∘ e)
      (k (fun i => D (some i)) (fun i => hd (some i))).some
      (Pieces.single _ (hd none)))⟩

def pieces (F : ι → sources.GermRep) [Finite ι] (h : ∀ i, IsCompact (F i).carrier) : Pieces F :=
  (pieces_exists F h).some

end Wormholes.Source.SmoothStack.GermRep
