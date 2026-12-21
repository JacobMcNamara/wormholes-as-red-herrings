module

public import Wormholes.SourceEnrichedChanges

/-!
# Making a groupoid descent cocycle strict

An isomorphism out of each local object makes the cocycle strict when
the targets agree literally and the comparison isomorphisms become
identities under these equalities. Given changes on some charts, the
cocycle prescribes a compatible change on their intersections with
any further chart. Flabbiness extends it to that chart.
-/

@[expose] public section

namespace Wormholes.Source.Change

open CategoryTheory Opposite Pseudofunctor

universe t u v u' v'
variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Cat.{v',u'}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

local notation "pseudofunctor" => F.toPseudofunctor'
local notation "R" f:arg => F.map (Quiver.Hom.op f)

variable (D : F.toPseudofunctor'.DescentData f)

/-- A change on a single member of the family. -/
abbrev Choice := Σ i : ι, From (D.obj i)

def Match (a b : Choice D) : Prop :=
  ∀ ⦃W : C⦄ (q : W ⟶ S) (g : W ⟶ X a.1) (k : W ⟶ X b.1)
    (hg : g ≫ f a.1 = q) (hk : k ≫ f b.1 = q),
    map (R g) a.2 = pre (D.hom q g k hg hk) (map (R k) b.2)

theorem Match.symm {a b : Choice D} (h : Match D a b) : Match D b a := by
  intro W q k g hk hg
  erw [h q g k hg hk,pre_pre,D.hom_comp q k g k hk hg hk,D.hom_self q k hk,pre_id]

theorem Match.refl (a : Choice D) [Mono (f a.1)] : Match D a a := by
  intro W q g k hg hk
  have e : k = g := (cancel_mono (f a.1)).mp (hk.trans hg.symm)
  subst k
  erw [D.hom_self q g hg,pre_id]

/-- A test object mapping to both the new chart and one old chart. -/
structure Overlap (A : Set (Choice D)) (j : ι) where
  old : Choice D
  mem : old ∈ A
  obj : C
  here : obj ⟶ X j
  there : obj ⟶ X old.1
  eq : there ≫ f old.1 = here ≫ f j

namespace Overlap

variable {D} {A : Set (Choice D)} {j : ι}

def prescribed (w : Overlap D A j) : From ((R w.here).toFunctor.obj (D.obj j)) :=
  pre (D.hom (w.here ≫ f j) w.here w.there rfl w.eq) (map (R w.there) w.old.2)

theorem restrict (w : Overlap D A j) {W : C} (a : W ⟶ w.obj)
    (q : W ⟶ X j) (hq : a ≫ w.here = q) :
    map (R a) w.prescribed =
      pre (((pseudofunctor).mapComp' w.here.op.toLoc a.op.toLoc q.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc,← op_comp,hq])).inv.toNatTrans.app (D.obj j))
        (pre (D.hom (q ≫ f j) q (a ≫ w.there) rfl
          (by rw [Category.assoc,w.eq,← Category.assoc,hq]))
          (map (R (a ≫ w.there)) w.old.2)) := by
  unfold prescribed
  erw [restrict_pre F (f := w.here) (g := w.there) (x := D.obj j) (y := D.obj w.old.1)
    _ _ a q (a ≫ w.there) hq rfl]
  erw [D.pullHom_hom a (w.here ≫ f j) (q ≫ f j)
    (by rw [← Category.assoc,hq]) w.here w.there rfl w.eq q (a ≫ w.there) hq rfl]

private theorem comp_inv_app {U V : Cat.{v',u'}} {L M N : U ⟶ V}
    (g : L ⟶ M) (e : M ≅ N) (u : U) :
    (g.toNatTrans.app u ≫ e.hom.toNatTrans.app u) ≫ e.inv.toNatTrans.app u =
      g.toNatTrans.app u := by
  rw [Category.assoc,← Cat.Hom₂.comp_app,Iso.hom_inv_id,Cat.Hom₂.id_app,Category.comp_id]

theorem compatible (h : ∀ x ∈ A, ∀ y ∈ A, Match D x y)
    {W : C} (q : W ⟶ X j) {x y : Overlap D A j} (a : W ⟶ x.obj) (b : W ⟶ y.obj)
    (ha : a ≫ x.here = q) (hb : b ≫ y.here = q) :
    map (R a) x.prescribed =
      pre ((DescentData.ofObj (F := pseudofunctor) (f := fun w : Overlap D A j => w.here)
        (D.obj j)).hom q a b ha hb) (map (R b) y.prescribed) := by
  have e : (a ≫ x.there) ≫ f x.old.1 = q ≫ f j := by
    rw [Category.assoc,x.eq,← Category.assoc,ha]
  have k : (b ≫ y.there) ≫ f y.old.1 = q ≫ f j := by
    rw [Category.assoc,y.eq,← Category.assoc,hb]
  erw [x.restrict a q ha,y.restrict b q hb,
    h _ x.mem _ y.mem (q ≫ f j) _ _ e k]
  simp only [DescentData.ofObj_hom]
  erw [pre_pre (D.hom (q ≫ f j) q (a ≫ x.there) rfl e),
    D.hom_comp (q ≫ f j) q (a ≫ x.there) (b ≫ y.there) rfl e k]
  erw [pre_pre,pre_pre,pre_pre]
  erw [comp_inv_app]
  rfl

end Overlap

/-- Extend a family of compatible changes by a change on any one chart. -/
theorem add_chart (hF : Flabby.{max t u v u' v'} F) {A : Set (Choice D)}
    (h : ∀ x ∈ A, ∀ y ∈ A, Match D x y) (j : ι) :
    ∃ s : From (D.obj j), ∀ x ∈ A, Match D ⟨j,s⟩ x := by
  obtain ⟨s,hs⟩ := hF (D.obj j) (X := fun w : Overlap D A j => w.obj)
    (fun w => w.here) (fun w => w.prescribed)
    (fun _ q _ _ a b ha hb => Overlap.compatible h q a b ha hb)
  refine ⟨s,?_⟩
  intro x hx W q g k hg hk
  change g ≫ f j = q at hg
  subst hg
  exact hs ⟨x,hx,W,g,k,hk⟩

/-- A cocycle on monomorphisms can be made strictly compatible without
changing its isomorphism class. No covering hypothesis is needed yet. -/
theorem compatible_changes [∀ i, Mono (f i)] (hF : Flabby.{max t u v u' v'} F) :
    ∃ s : ∀ i, From (D.obj i), ∀ i j, Match D ⟨i,s i⟩ ⟨j,s j⟩ := by
  let good : Set (Set (Choice D)) := {A | ∀ x ∈ A, ∀ y ∈ A, Match D x y}
  have upper : ∀ c ⊆ good, IsChain (· ⊆ ·) c → c.Nonempty → ∃ A ∈ good, ∀ a ∈ c, a ⊆ A := by
    intro c hc hc' _
    refine ⟨⋃₀ c,?_,fun a ha => Set.subset_sUnion_of_mem ha⟩
    rintro x ⟨a,ha,hx⟩ y ⟨b,hb,hy⟩
    rcases hc'.total ha hb with h | h
    · exact hc hb x (h hx) y hy
    · exact hc ha x hx y (h hy)
  obtain ⟨A,_,ha,hmax⟩ := zorn_subset_nonempty good upper ∅
    (fun _ hx => False.elim hx)
  have ex (i : ι) : ∃ s : From (D.obj i), (⟨i,s⟩ : Choice D) ∈ A := by
    obtain ⟨s,hs⟩ := add_chart D hF ha i
    let p : Choice D := ⟨i,s⟩
    have hi : insert p A ∈ good := by
      rintro x (rfl | hx) y (rfl | hy)
      · exact Match.refl D _
      · exact hs _ hy
      · exact Match.symm D (hs _ hx)
      · exact ha x hx y hy
    exact ⟨s,hmax hi (Set.subset_insert p A) (Set.mem_insert _ _)⟩
  choose s hs using ex
  exact ⟨s,fun i j => ha _ (hs i) _ (hs j)⟩

end Wormholes.Source.Change
