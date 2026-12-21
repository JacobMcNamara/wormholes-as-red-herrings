module

public import TauCeti.Topology.Homotopy.HomotopyPullback.Basic
import all TauCeti.Topology.Homotopy.HomotopyPullback.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The one-dimensional part of homotopy descent

The comparison into the double mapping-path space is tested *before*
taking fundamental groupoids. A point includes the identification on
the intersection. A path includes a filling of the compatibility square.
This gives effectivity and fullness. There is no general faithfulness
claim for restriction to a pair of opens.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.PathDescent

open CategoryTheory TauCeti
open scoped unitInterval

universe u v w z
variable {A : Type u} {B : Type v} {C : Type w} {X : Type z}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace X]

local notation "Π₁" => FundamentalGroupoid.map
local notation "at₀" => FundamentalGroupoid.mk

theorem loops {f : C(A,B)} (hf : f.IsWeakHomotopyEquivalence) (x : FundamentalGroupoid A) :
    Function.Bijective (fun p : x ⟶ x => (Π₁ f).map p) := by
  have h := hf.mapOfEq_bijective (rfl : f x.as = _)
  have e : FundamentalGroup.mapOfEq f (rfl : f x.as = _) = FundamentalGroup.map f x.as := by
    ext p
    change 𝟙 _ ≫ (Π₁ f).map p.asHom ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id]
    rfl
  rw [e] at h
  constructor
  · intro p q hp
    exact congrArg End.asHom (h.injective (a₁ := .of p) (a₂ := .of q) (End.ext hp))
  · intro p
    obtain ⟨q,hq⟩ := h.surjective (.of p)
    exact ⟨q.asHom,congrArg End.asHom hq⟩

/-- Weak equivalences preserve and reflect all path classes with prescribed endpoints. -/
theorem paths {f : C(A,B)} (hf : f.IsWeakHomotopyEquivalence) (x y : FundamentalGroupoid A) :
    Function.Bijective (fun p : x ⟶ y => (Π₁ f).map p) := by
  constructor
  · intro p q hp
    change (Π₁ f).map p = (Π₁ f).map q at hp
    apply (cancel_mono (Groupoid.inv p)).mp
    apply (loops hf x).injective
    dsimp only
    rw [Functor.map_comp, Functor.map_comp, hp]
  · intro u
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective u
    obtain ⟨δ⟩ := hf.joined_iff.mp (show Joined (f x.as) (f y.as) from ⟨γ⟩)
    let q : x ⟶ y := Path.Homotopic.Quotient.mk δ
    obtain ⟨p,hp⟩ := (loops hf x).surjective (u ≫ Groupoid.inv ((Π₁ f).map q))
    change (Π₁ f).map p = _ at hp
    refine ⟨p ≫ q,?_⟩
    dsimp only
    rw [Functor.map_comp,hp,Category.assoc,Groupoid.inv_comp,Category.comp_id]

theorem map_map (f : C(A,B)) (g : C(B,C)) {x y : FundamentalGroupoid A} (p : x ⟶ y) :
    (Π₁ g).map ((Π₁ f).map p) = (Π₁ (g.comp f)).map p :=
  Path.Homotopic.Quotient.map_comp.symm

theorem pair_injective {f : C(X,A)} {g : C(X,B)}
    (h : (f.prodMk g).IsWeakHomotopyEquivalence)
    {x y : FundamentalGroupoid X} {p q : x ⟶ y}
    (h₁ : (Π₁ f).map p = (Π₁ f).map q) (h₂ : (Π₁ g).map p = (Π₁ g).map q) : p = q := by
  apply (paths h x y).injective
  have project : ∀ t : x ⟶ y, (Π₁ (f.prodMk g)).map t =
      Path.Homotopic.prod ((Π₁ f).map t) ((Π₁ g).map t) := by
    rintro ⟨t⟩; rfl
  dsimp only
  rw [project,project,h₁,h₂]

private theorem paths_of_square {a b c d : A} (p : Path a b) (q : Path c d)
    {i : a = c} {j : b = d}
    (h : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) ≫
        eqToHom (congrArg at₀ j) = eqToHom (congrArg at₀ i) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q)) :
    p.Homotopic (q.cast i j) := by
  cases i
  cases j
  rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp] at h
  exact (FundamentalGroupoid.fromPath_eq_iff_homotopic p q).mp h

private theorem constant {a b : A} (p : Path a b) (e : a = b) (h : ∀ t, p t = a) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) = eqToHom (congrArg at₀ e) := by
  cases e
  have : p = Path.refl a := by ext t; exact h t
  subst p
  rfl

open TauCeti.HomotopyPullback
variable {f : C(A,B)} {g : C(C,B)} {i : C(X,A)} {j : C(X,C)} (w : f.comp i = g.comp j)

def side (x : FundamentalGroupoid X) :
    (Π₁ f).obj ((Π₁ i).obj x) ⟶ (Π₁ g).obj ((Π₁ j).obj x) :=
  eqToHom (congrArg at₀ (DFunLike.congr_fun w x.as))

private theorem side_spec (x : FundamentalGroupoid X) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (path (liftStrict w x.as))) =
      side w x :=
  constant _ (DFunLike.congr_fun w x.as) (fun _ => rfl)

/-- Every point in the homotopy pullback is in the component of a global
point. The comparison arrow over the intersection is the given one. -/
theorem effective (h : (liftStrict w).IsWeakHomotopyEquivalence)
    (a : FundamentalGroupoid A) (c : FundamentalGroupoid C)
    (p : (Π₁ f).obj a ⟶ (Π₁ g).obj c) :
    ∃ (x : FundamentalGroupoid X) (u : (Π₁ i).obj x ⟶ a) (v : (Π₁ j).obj x ⟶ c),
      (Π₁ f).map u ≫ p = side w x ≫ (Π₁ g).map v := by
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  let y : HomotopyPullback f g := mk' a.as c.as q
  obtain ⟨x,⟨r⟩⟩ := h.exists_joined y
  let t : at₀ (liftStrict w x) ⟶ at₀ y := Path.Homotopic.Quotient.mk r
  refine ⟨at₀ x, (Π₁ (fst f g)).map t, (Π₁ (snd f g)).map t,?_⟩
  erw [map_map,map_map,← side_spec]
  exact (FundamentalGroupoidFunctor.homotopicMapsNatIso (homotopy f g)).naturality t

/-- The square in the fundamental groupoid supplies an actual homotopy
relative to both ends. Its transpose is the family of transitions along
a path in the double mapping-path space. -/
theorem fill (h : (liftStrict w).IsWeakHomotopyEquivalence)
    (x y : FundamentalGroupoid X)
    (u : (Π₁ i).obj x ⟶ (Π₁ i).obj y) (v : (Π₁ j).obj x ⟶ (Π₁ j).obj y)
    (e : (Π₁ f).map u ≫ side w y = side w x ≫ (Π₁ g).map v) :
    ∃ p : x ⟶ y, (Π₁ i).map p = u ∧ (Π₁ j).map p = v := by
  obtain ⟨a,rfl⟩ := Path.Homotopic.Quotient.mk_surjective u
  obtain ⟨c,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
  obtain ⟨H⟩ := paths_of_square (a.map f.continuous) (c.map g.continuous)
    (i := DFunLike.congr_fun w x.as) (j := DFunLike.congr_fun w y.as) e
  let z : (f.comp a.toContinuousMap).Homotopy (g.comp c.toContinuousMap) :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := H.apply_zero
      map_one_left := H.apply_one }
  let p : Path (liftStrict w x.as) (liftStrict w y.as) :=
    { toContinuousMap := lift a.toContinuousMap c.toContinuousMap z
      source' := HomotopyPullback.ext a.source c.source (fun s => H.source s)
      target' := HomotopyPullback.ext a.target c.target (fun s => H.target s) }
  obtain ⟨q,hq⟩ := (paths h x y).surjective (Path.Homotopic.Quotient.mk p)
  change (Π₁ (liftStrict w)).map q = _ at hq
  refine ⟨q,?_,?_⟩
  · have h₁ := congrArg (Π₁ (fst f g)).map hq
    rw [map_map] at h₁
    exact h₁
  · have h₂ := congrArg (Π₁ (snd f g)).map hq
    rw [map_map] at h₂
    exact h₂

end Wormholes.Source.PathDescent
