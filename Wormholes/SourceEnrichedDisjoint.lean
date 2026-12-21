module

public import Wormholes.SourceCartesian
public import Wormholes.SourceBinaryLift
public import Wormholes.SourceEmpty

/-!
# Disjoint restriction for a prestack

If the base of an existing object is covered by pairwise disjoint
subobjects, maps out of the object over a fixed base arrow can be
specified independently on all the pieces. The source objects and
arrows into it are already given. Only descent of morphisms is used,
so this applies in every simplicial degree.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe t u v u' v'
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {J : GrothendieckTopology C} [F.IsPrestack J]

/-- Even for a prestack the empty cover gives unique morphisms over
the empty domain, if the objects in question are given. -/
@[instance_reducible] def uniqueOfEmptyCover {S : C} (h : (⊥ : Sieve S) ∈ J S)
    (x y : F.obj (.mk (op S))) : Unique (x ⟶ y) := by
  let p := F.toDescentData (X := fun _ : Empty => S) (emptyFamily S)
  have hf : Sieve.ofArrows (fun _ : Empty => S) (emptyFamily S) ∈ J S := by
    rwa [Sieve.ofArrows,Presieve.ofArrows_of_isEmpty,Sieve.generate_bot]
  let ff : p.FullyFaithful := F.fullyFaithfulToDescentData _ hf
  let a : p.obj x ⟶ p.obj y := { hom i := i.elim, comm _ _ i := i.elim }
  exact ⟨⟨ff.preimage a⟩,fun _ => ff.map_injective
    (Pseudofunctor.DescentData.hom_ext fun i => i.elim)⟩

namespace DisjointCover

variable [hG : ∀ M : C, IsGroupoid (F.obj (.mk (op M)))]
  {I : Type t} {X : I → F.CoGrothendieck} {S Y : F.CoGrothendieck}
  (l : ∀ i, X i ⟶ S) [∀ i, Mono (l i).base]
  (hc : Sieve.ofArrows (fun i => (X i).base) (fun i => (l i).base) ∈ J S.base)
  (hd : ∀ ⦃i j : I⦄, i ≠ j → ∀ {W : C} (a : W ⟶ (X i).base) (b : W ⟶ (X j).base),
    a ≫ (l i).base = b ≫ (l j).base → (⊥ : Sieve W) ∈ J W)

include hc hd in
theorem vertical {w : F.obj (.mk (op S.base))}
    (r : ∀ i, X i ⟶ (ι F S.base).obj w) (hr : ∀ i, (r i).base = (l i).base) :
    ∃! a : S.fiber ⟶ w, ∀ i, l i ≫ (ι F S.base).map a = r i := by
  let f i := (l i).base
  let p := F.toDescentData f
  let ff : p.FullyFaithful := F.fullyFaithfulToDescentData f hc
  choose t ht using fun i => (homOverEquiv (X := X i) (Y := (ι F S.base).obj w)
    (f i)).surjective ⟨r i, hr i⟩
  have hi (i : I) : IsIso (l i).fiber := (hG _).all_isIso _
  let d (i : I) : (p.obj S.fiber).obj i ⟶ (p.obj w).obj i :=
    @inv _ _ _ _ (l i).fiber (hi i) ≫ t i
  have comm : ∀ ⦃W : C⦄ (q : W ⟶ S.base) ⦃i j : I⦄
      (a : W ⟶ (X i).base) (b : W ⟶ (X j).base) (ha : a ≫ f i = q) (hb : b ≫ f j = q),
      (F.map a.op.toLoc).toFunctor.map (d i) ≫ (p.obj w).hom q a b ha hb =
        (p.obj S.fiber).hom q a b ha hb ≫ (F.map b.op.toLoc).toFunctor.map (d j) := by
    intro W q i j a b ha hb
    by_cases h : i = j
    · subst j
      have e : b = a := (cancel_mono (l i).base).mp (hb.trans ha.symm)
      subst b
      rw [Pseudofunctor.DescentData.hom_self _ _ _ ha,
        Pseudofunctor.DescentData.hom_self _ _ _ ha,Category.comp_id,Category.id_comp]
    · exact (uniqueOfEmptyCover (F := F) (hd h a b (ha.trans hb.symm)) _ _).uniq _ |>.trans
        ((uniqueOfEmptyCover (F := F) (hd h a b (ha.trans hb.symm)) _ _).uniq _).symm
  let m : p.obj S.fiber ⟶ p.obj w := { hom := d, comm := comm }
  have iff (a : S.fiber ⟶ w) (i : I) :
      l i ≫ (ι F S.base).map a = r i ↔ (p.map a).hom i = d i := by
    have he : homOver (X := X i) (Y := (ι F S.base).obj w) (f i) (t i) = r i :=
      congrArg Subtype.val (ht i)
    rw [← he]
    erw [Binary.homOver_post (f i) (X i).fiber (l i).fiber a]
    erw [(homOver_injective (X := X i) (Y := (ι F S.base).obj w) (f i)).eq_iff]
    have := hi i
    exact (IsIso.eq_inv_comp (l i).fiber).symm
  refine ⟨ff.preimage m,fun i => (iff _ i).mpr ?_,?_⟩
  · rw [ff.map_preimage]
  · intro a ha
    apply ff.map_injective
    rw [ff.map_preimage]
    exact Pseudofunctor.DescentData.hom_ext fun i => (iff a i).mp (ha i)

include hc hd in
/-- Glue maps over a prescribed base map, including uniqueness of the
resulting lift. -/
theorem desc (f : S.base ⟶ Y.base) (p : ∀ i, X i ⟶ Y)
    (hp : ∀ i, (l i).base ≫ f = (p i).base) :
    ∃! t : S ⟶ Y, t.base = f ∧ ∀ i, l i ≫ t = p i := by
  let w := (F.map f.op.toLoc).toFunctor.obj Y.fiber
  let q : (ι F S.base).obj w ⟶ Y := cartesianLift (F := F) Y.fiber f
  have lifts (i : I) := factor_base (p i) q (l i).base (hp i)
  choose r hr using fun i => (lifts i).exists
  obtain ⟨a,ha,hu⟩ := vertical l hc hd r (fun i => (hr i).1)
  refine ⟨(ι F S.base).map a ≫ q,⟨?_,?_⟩,?_⟩
  · exact Category.id_comp f
  · intro i
    erw [← Category.assoc,ha i]
    exact (hr i).2
  · rintro t ⟨ht,ht'⟩
    obtain ⟨b,hb⟩ := (homOverEquiv (X := S) (Y := Y) f).surjective ⟨t,ht⟩
    have he : (ι F S.base).map b ≫ q = t :=
      (homOver_factor (X := S) (Y := Y) f b).symm.trans (congrArg Subtype.val hb)
    have hba : b = a := by
      apply hu
      intro i
      apply (lifts i).unique _ (hr i)
      exact ⟨Category.comp_id _,by erw [Category.assoc,he,ht' i]⟩
    rw [← he,hba]
    rfl

end DisjointCover
end Wormholes.Source
