module

public import Wormholes.SourcePathDescent
import all TauCeti.Topology.Homotopy.HomotopyPullback.Basic

/-!
# Homotopy-coherent restriction

The comparison of two iterated restrictions need not be constant.
A commutative square of path classes gives a path between the specified
triples in a homotopy pullback, with the required projections. We move
both endpoints, carrying the original transition along, then use a
homotopy relative to the endpoints at the far end.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.PathDescent

open CategoryTheory TauCeti TauCeti.HomotopyPullback
open scoped unitInterval

universe u v w z
variable {A : Type u} {B : Type v} {C : Type w} {X : Type z}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace X]

local notation "Π₁" => FundamentalGroupoid.map
local notation "at₀" => FundamentalGroupoid.mk

/-- Trajectory of a point as an arrow in the fundamental groupoid. -/
abbrev arrow {x y : A} (p : Path x y) : at₀ x ⟶ at₀ y := Path.Homotopic.Quotient.mk p

theorem eval_trans {a b c : C(A,B)} (F : a.Homotopy b) (secondHomotopy : b.Homotopy c) (x : A) :
    (F.trans secondHomotopy).evalAt x = (F.evalAt x).trans (secondHomotopy.evalAt x) := by
  ext t
  change (F.trans secondHomotopy) (t,x) = _
  rw [ContinuousMap.Homotopy.trans_apply,Path.trans_apply]
  split_ifs <;> rfl

private def along {a b : A} (p : Path a b) : (ContinuousMap.const I a).Homotopy p.toContinuousMap where
  toFun z := p (z.1 * z.2)
  continuous_toFun := p.continuous.comp (continuous_fst.mul continuous_snd)
  map_zero_left t := by simp
  map_one_left t := by simp

private theorem along_apply {a b : A} (p : Path a b) (t s : I) :
    (along p).evalAt t s = p (s * t) := rfl

private theorem along_symm {a b : A} (p : Path a b) (t s : I) :
    (along p).symm.evalAt t s = p (σ s * t) := rfl

variable {f : C(A,B)} {g : C(C,B)} {a a' : A} {c c' : C}

private theorem vertical {p q : Path (f a) (g c)} (e : arrow p = arrow q) :
    ∃ t : at₀ (mk' a c p : HomotopyPullback f g) ⟶ at₀ (mk' a c q),
      (Π₁ (fst f g)).map t = 𝟙 (at₀ a) ∧ (Π₁ (snd f g)).map t = 𝟙 (at₀ c) := by
  obtain ⟨H⟩ := (FundamentalGroupoid.fromPath_eq_iff_homotopic p q).mp e
  let r : Path (mk' a c p : HomotopyPullback f g) (mk' a c q) :=
    { toFun t := mk' a c (H.eval t)
      continuous_toFun := by
        refine (continuous_const.prodMk (continuous_const.prodMk ?_)).subtype_mk _
        exact ContinuousMap.continuous_of_continuous_uncurry _ H.continuous
      source' := HomotopyPullback.ext rfl rfl (fun s => H.apply_zero s)
      target' := HomotopyPullback.ext rfl rfl (fun s => H.apply_one s) }
  exact ⟨arrow r,rfl,rfl⟩

private theorem transport_path (u : Path a a') (v : Path c c') (p : Path (f a) (g c)) :
    ∃ t : at₀ (mk' a c ((Path.refl (f a)).trans (p.trans (Path.refl _))) :
        HomotopyPullback f g) ⟶ at₀ (mk' a' c'
          ((u.map f.continuous).symm.trans (p.trans (v.map g.continuous)))),
      (Π₁ (fst f g)).map t = arrow u ∧ (Π₁ (snd f g)).map t = arrow v := by
  let m : (ContinuousMap.const I (f a)).Homotopy (ContinuousMap.const I (g c)) :=
    { toFun z := p z.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ => p.source
      map_one_left := fun _ => p.target }
  let U := along (u.map f.continuous)
  let V := along (v.map g.continuous)
  let H : (f.comp u.toContinuousMap).Homotopy (g.comp v.toContinuousMap) :=
    U.symm.trans (m.trans V)
  let r : Path (mk' a c ((Path.refl (f a)).trans (p.trans (Path.refl _))) :
      HomotopyPullback f g) (mk' a' c'
        ((u.map f.continuous).symm.trans (p.trans (v.map g.continuous)))) :=
    { toContinuousMap := lift u.toContinuousMap v.toContinuousMap H
      source' := HomotopyPullback.ext u.source v.source (fun s => by
        change (U.symm.trans (m.trans V)).evalAt 0 s = (_ : Path _ _) s
        rw [eval_trans,eval_trans,Path.trans_apply,Path.trans_apply]
        split_ifs
        · erw [along_symm (u.map f.continuous)]; simp
        · rw [Path.trans_apply,Path.trans_apply]
          split_ifs
          · rfl
          · erw [along_apply (v.map g.continuous)]; simp)
      target' := HomotopyPullback.ext u.target v.target (fun s => by
        change (U.symm.trans (m.trans V)).evalAt 1 s = (_ : Path _ _) s
        rw [eval_trans,eval_trans,Path.trans_apply,Path.trans_apply]
        split_ifs
        · erw [along_symm (u.map f.continuous)]; simp
        · rw [Path.trans_apply,Path.trans_apply]
          split_ifs
          · rfl
          · erw [along_apply (v.map g.continuous)]; simp) }
  exact ⟨arrow r,rfl,rfl⟩

/-- Compatibility after truncation is sufficient to interpolate, keeping
both specified transitions in the untruncated pullback. -/
private theorem square (p : Path (f a) (g c)) (q : Path (f a') (g c'))
    (u : at₀ a ⟶ at₀ a') (v : at₀ c ⟶ at₀ c')
    (e : (Π₁ f).map u ≫ arrow q = arrow p ≫ (Π₁ g).map v) :
    ∃ t : at₀ (mk' a c p : HomotopyPullback f g) ⟶ at₀ (mk' a' c' q),
      (Π₁ (fst f g)).map t = u ∧ (Π₁ (snd f g)).map t = v := by
  obtain ⟨b,rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  obtain ⟨d,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
  have start : arrow p = arrow ((Path.refl (f a)).trans (p.trans (Path.refl _))) := by
    change arrow p = 𝟙 (at₀ _) ≫ arrow p ≫ 𝟙 (at₀ _)
    rw [Category.id_comp,Category.comp_id]
  have stop : arrow ((b.map f.continuous).symm.trans (p.trans (d.map g.continuous))) =
      arrow q := by
    change Groupoid.inv ((Π₁ f).map (arrow b)) ≫ arrow p ≫ (Π₁ g).map (arrow d) = _
    erw [← e,← Category.assoc,Groupoid.inv_comp,Category.id_comp]
  obtain ⟨t,ht,ht'⟩ := vertical (f := f) (g := g) (a := a) (c := c) start
  obtain ⟨r,hr,hr'⟩ := transport_path (f := f) (g := g) b d p
  obtain ⟨s,hs,hs'⟩ := vertical (f := f) (g := g) (a := a') (c := c') stop
  refine ⟨t ≫ r ≫ s,?_,?_⟩
  · erw [Functor.map_comp,Functor.map_comp,ht,hr,hs,Category.id_comp,Category.comp_id]
  · erw [Functor.map_comp,Functor.map_comp,ht',hr',hs',Category.id_comp,Category.comp_id]

variable {i : C(X,A)} {j : C(X,C)} (H : (f.comp i).Homotopy (g.comp j))

theorem effective_cone (h : (lift i j H).IsWeakHomotopyEquivalence)
    (a : FundamentalGroupoid A) (c : FundamentalGroupoid C)
    (p : (Π₁ f).obj a ⟶ (Π₁ g).obj c) :
    ∃ (x : FundamentalGroupoid X) (u : (Π₁ i).obj x ⟶ a) (v : (Π₁ j).obj x ⟶ c),
      (Π₁ f).map u ≫ p = arrow (H.evalAt x.as) ≫ (Π₁ g).map v := by
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  let y : HomotopyPullback f g := mk' a.as c.as q
  obtain ⟨x,⟨r⟩⟩ := h.exists_joined y
  let t : at₀ (lift i j H x) ⟶ at₀ y := arrow r
  refine ⟨at₀ x, (Π₁ (fst f g)).map t, (Π₁ (snd f g)).map t,?_⟩
  erw [map_map,map_map]
  exact (FundamentalGroupoidFunctor.homotopicMapsNatIso (homotopy f g)).naturality t

theorem fill_cone (h : (lift i j H).IsWeakHomotopyEquivalence)
    (x y : FundamentalGroupoid X)
    (u : (Π₁ i).obj x ⟶ (Π₁ i).obj y) (v : (Π₁ j).obj x ⟶ (Π₁ j).obj y)
    (e : (Π₁ f).map u ≫ arrow (H.evalAt y.as) = arrow (H.evalAt x.as) ≫ (Π₁ g).map v) :
    ∃ p : x ⟶ y, (Π₁ i).map p = u ∧ (Π₁ j).map p = v := by
  obtain ⟨t,ht,ht'⟩ := square (f := f) (g := g) (a := i x.as) (c := j x.as) (a' := i y.as)
    (c' := j y.as) (H.evalAt x.as) (H.evalAt y.as) u v e
  obtain ⟨q,hq⟩ := (paths h x y).surjective t
  change (Π₁ (lift i j H)).map q = t at hq
  refine ⟨q,?_,?_⟩
  · have h₁ := (congrArg (Π₁ (fst f g)).map hq).trans ht
    rw [map_map] at h₁
    exact h₁
  · have h₂ := (congrArg (Π₁ (snd f g)).map hq).trans ht'
    rw [map_map] at h₂
    exact h₂

end Wormholes.Source.PathDescent
