module

public import Wormholes.SourceCompatibleLocalMaps

/-!
# Vertical maps between gluings of an indexed family

A compatible family with fixed base maps identifies the descent datum
with the restrictions of the target. The comparison of two such
identifications descends uniquely by full faithfulness.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Indexed

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe v u v' u' w
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {I : Type w} {S : C} {X : I → C} {f : ∀ i, X i ⟶ S} (D : F.DescentData f)
  {z z' : F.obj (.mk (op S))}

private theorem post_iff (m : D ⟶ (F.toDescentData f).obj z)
    (n : D ⟶ (F.toDescentData f).obj z') (a : z ⟶ z') :
    (∀ i, Binary.leg (F := F) (f i) (m.hom i) ≫ (ι F S).map a =
      Binary.leg (F := F) (f i) (n.hom i)) ↔ m ≫ (F.toDescentData f).map a = n := by
  have h (i : I) :
      Binary.leg (F := F) (f i) (m.hom i) ≫ (ι F S).map a =
        Binary.leg (F := F) (f i) (n.hom i) ↔
      (m ≫ (F.toDescentData f).map a).hom i = n.hom i := by
    unfold Binary.leg
    erw [Binary.homOver_post (f i) (D.obj i) (m.hom i) a]
    exact (homOver_injective (F := F) (X := patch D i) (Y := .mk S z') (f i)).eq_iff
  exact ⟨fun e => Pseudofunctor.DescentData.hom_ext fun i => (h i).mp (e i),
    fun e i => (h i).mpr (congrArg (fun r => r.hom i) e)⟩

variable [∀ T : C, IsGroupoid (F.obj (.mk (op T)))]

private theorem iso_of_matches
    (t : ∀ i, patch D i ⟶ (.mk S z : F.CoGrothendieck))
    (bt : ∀ i, (t i).base = f i) (ht : Matches D t) :
    ∃ m : D ≅ (F.toDescentData f).obj z,
      ∀ i, Binary.leg (F := F) (f i) (m.hom.hom i) = t i := by
  let l (i : I) := homOverEquiv (F := F) (X := patch D i) (Y := .mk S z) (f i)
  let v (i : I) := (l i).symm ⟨t i, bt i⟩
  have e (i : I) : Binary.leg (F := F) (f i) (v i) = t i :=
    congrArg Subtype.val ((l i).apply_symm_apply ⟨t i, bt i⟩)
  have hv : Matches D (fun i => Binary.leg (F := F) (f i) (v i)) := by
    rw [funext e]
    exact ht
  obtain ⟨m, hm⟩ := (matches_iff D z v).mp hv
  let d : D ≅ (F.toDescentData f).obj z :=
    Pseudofunctor.DescentData.isoMk (fun i => asIso (m.hom i)) m.comm
  refine ⟨d, fun i => ?_⟩
  change Binary.leg (F := F) (f i) (m.hom i) = t i
  rw [hm]
  exact e i

variable {J : GrothendieckTopology C} [F.IsStack J]

theorem vertical (hf : Sieve.ofArrows X f ∈ J S)
    (t : ∀ i, patch D i ⟶ (.mk S z : F.CoGrothendieck))
    (s : ∀ i, patch D i ⟶ (.mk S z' : F.CoGrothendieck))
    (bt : ∀ i, (t i).base = f i) (bs : ∀ i, (s i).base = f i)
    (ht : Matches D t) (hs : Matches D s) :
    ∃! a : z ⟶ z', ∀ i, t i ≫ (ι F S).map a = s i := by
  obtain ⟨m, hm⟩ := iso_of_matches D t bt ht
  obtain ⟨n, hn⟩ := iso_of_matches D s bs hs
  have eq (a : z ⟶ z') :
      (∀ i, t i ≫ (ι F S).map a = s i) ↔ m.hom ≫ (F.toDescentData f).map a = n.hom := by
    rw [← post_iff D]
    simp only [hm, hn]
  have := F.isEquivalence_toDescentData f hf
  let a := (F.toDescentData f).preimage (m.inv ≫ n.hom)
  have ha : (F.toDescentData f).map a = m.inv ≫ n.hom := Functor.map_preimage _ _
  refine ⟨a, (eq a).mpr ?_, ?_⟩
  · rw [ha, m.hom_inv_id_assoc]
  · intro b hb
    apply (F.toDescentData f).map_injective
    apply (cancel_epi m.hom).mp
    rw [ha, m.hom_inv_id_assoc]
    exact (eq b).mp hb

end Wormholes.Source.Indexed
