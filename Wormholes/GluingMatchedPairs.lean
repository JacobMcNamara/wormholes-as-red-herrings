module

public import Wormholes.GluingDecomposition
public import Wormholes.GluingMatchingSeparate
public import Wormholes.SpatialKetBoundaryPullback

/-!
# All boundary components and their mates

Direct all the components outwards. After this change, every port has a
unique mate of opposite direction. The matching records the isomorphism
of the two labels as well as the permutation of the positions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps
open Boundary (paired)
universe w u v

variable {Component : Type u} [Groupoid.{v} Component] {hermitianData : Boundary.HermitianData Component}
  {A B X Y U V : Boundary.{w} Component}

namespace GluingDiagram.Decomposition

variable (r : Decomposition hermitianData A B) (p : BoundaryTest hermitianData)

/-- Put the first ends of all edges, including the components that remain after gluing, on the
left and the reversed ends on the right. -/
def arrange :
    A.sum (hermitianData.dual B) ⟶ (B.sum r.inside).sum (hermitianData.dual (B.sum r.inside)) :=
  paired r.split (𝟙 _) ≫ paired (inv (show (B.sum r.inside).sum (hermitianData.dual r.inside) ⟶ _
    from Boundary.assoc B r.inside (hermitianData.dual r.inside))) (𝟙 _) ≫
    Boundary.assoc _ _ _ ≫ paired (𝟙 _)
      ((show _ ⟶ _ from Boundary.swap _ _) ≫
        eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime B r.inside).symm)

theorem pull_arrange (b : p.Maps B) (x : p.Maps r.inside) :
    pull p.componentFunctor r.arrange (p.asOutgoing (join p.componentFunctor b x)
      (join p.componentFunctor b x)) =
      p.asOutgoing b (pull p.componentFunctor r.split (join p.componentFunctor b (p.asOutgoing x x))) := by
  unfold BoundaryTest.asOutgoing
  erw [arrange, pull_comp, pull_comp, pull_comp, pull_pair, pull_id, pull_comp,
    p.forgetArrowOfTime.incoming_join, pull_swap, p.pull_assoc, pull_pair, pull_id,
    p.pull_inv (p.pull_assoc _ _ _), pull_pair, pull_id]

def Valid (c : p.Maps (A.sum (hermitianData.dual B))) : Prop :=
  ∃ x, pull p.componentFunctor r.arrange (p.asOutgoing x x) = c

theorem valid_asOutgoing (a : p.Maps A) (b : p.Maps B) :
    r.Valid p (p.asOutgoing b a) ↔ r.rel p a b := by
  constructor
  · rintro ⟨z,hz⟩
    induction z using p.cases_pair with
    | h y x =>
      rw [r.pull_arrange] at hz
      simp only [BoundaryTest.asOutgoing, join_eq, p.forgetArrowOfTime.incoming_inj.eq_iff] at hz
      obtain ⟨hy,rfl⟩ := hz
      exact ⟨x,hy⟩
  · rintro ⟨x,hx⟩
    exact ⟨join p.componentFunctor b x, by rw [r.pull_arrange, hx]⟩

/-- Exchange the two ends of each edge in standard coordinates. -/
def exchange (hermitianData : Boundary.HermitianData Component) (X : Boundary.{w} Component) :
    X.sum (hermitianData.dual X) ⟶ hermitianData.dual (X.sum (hermitianData.dual X)) :=
  reverseMap hermitianData X X ≫ eqToHom (Boundary.map_sum hermitianData.reverseArrowOfTime X
    (hermitianData.dual X)).symm

theorem pull_exchange (x y : p.Maps X) :
    pull p.componentFunctor (exchange hermitianData X) (p.forgetArrowOfTime.incoming (p.asOutgoing x y)) =
      p.asOutgoing y x := by
  unfold BoundaryTest.asOutgoing
  erw [exchange, pull_comp, p.forgetArrowOfTime.incoming_join, reverseMap, pull_comp, pull_pair, pull_id,
    p.forgetArrowOfTime.incoming_twice, ← pull_comp, Boundary.HermitianData.eta, eqToHom_trans,
    eqToHom_refl, pull_id, pull_swap]

/-- Follow each component to the opposite end of its edge, carrying the full
label isomorphism. -/
def mate : A.sum (hermitianData.dual B) ⟶ hermitianData.dual (A.sum (hermitianData.dual B)) :=
  r.arrange ≫ exchange hermitianData (B.sum r.inside) ≫ inv (hermitianData.inverseDualIso r.arrange)

theorem mate_criterion (z : p.Maps (A.sum (hermitianData.dual B))) :
    r.Valid p z ↔ pull p.componentFunctor r.mate (p.forgetArrowOfTime.incoming z) = z := by
  obtain ⟨y,rfl⟩ : ∃ y, pull p.componentFunctor r.arrange y = z :=
    ⟨pull p.componentFunctor (inv r.arrange) z, by rw [← pull_comp, IsIso.hom_inv_id, pull_id]⟩
  induction y using p.cases_asOutgoing with
  | h a b =>
    rw [mate, pull_comp, pull_comp, p.forgetArrowOfTime.incoming_natural, ← pull_comp p.componentFunctor (inv _),
      IsIso.inv_hom_id, pull_id, pull_exchange, (pull_injective p.componentFunctor _).eq_iff]
    simp only [Valid, (pull_injective p.componentFunctor _).eq_iff, BoundaryTest.asOutgoing, join_eq,
      p.forgetArrowOfTime.incoming_inj.eq_iff]
    exact ⟨fun ⟨_, h₁,h₂⟩ => ⟨h₂.symm.trans h₁,h₁.symm.trans h₂⟩,
      fun h => ⟨b, rfl, h.2⟩⟩

/-- The valid families of test maps of a decomposition separate all changes of boundary identification into its
ports. Boolean tests on signed representables suffice. -/
theorem separate {f g : X ⟶ A.sum (hermitianData.dual B)}
    (h : ∀ (K : Component) (z : (BoundaryTest.signed hermitianData K).Maps _),
      r.Valid (BoundaryTest.signed hermitianData K) z →
      pull (BoundaryTest.signed hermitianData K).componentFunctor f z = pull (BoundaryTest.signed hermitianData
        K).componentFunctor g z) : f = g := by
  apply (cancel_mono r.arrange).mp
  apply BoundaryTest.signed_asOutgoing_ext
  intro K x
  rw [pull_comp, pull_comp]
  exact h K _ ⟨x, rfl⟩

theorem mate_twice : r.mate ≫ hermitianData.inverseDualIso r.mate = hermitianData.eta _ := by
  apply (cancel_mono (eqToHom (hermitianData.dual_sq (A.sum (hermitianData.dual B))))).mp
  apply r.separate
  intro K z hz
  have hh := (r.mate_criterion _ z).mp hz
  rw [Boundary.HermitianData.eta, eqToHom_trans, eqToHom_refl, pull_id, pull_comp,
    ← ForgetArrowOfTime.incoming_twice, pull_comp, ← ForgetArrowOfTime.incoming_natural, hh, hh]

/-- The compatible families of test maps determine the matching uniquely, including
the label isomorphisms. -/
theorem mate_unique {f : A.sum (hermitianData.dual B) ⟶ hermitianData.dual (A.sum (hermitianData.dual B))}
    (h : ∀ (K : Component) (z : (BoundaryTest.signed hermitianData K).Maps _),
      r.Valid (BoundaryTest.signed hermitianData K) z →
      pull (BoundaryTest.signed hermitianData K).componentFunctor f ((BoundaryTest.signed hermitianData
        K).forgetArrowOfTime.incoming z) = z) : f = r.mate := by
  apply (cancel_mono (hermitianData.inverseDualIso r.mate ≫ eqToHom (hermitianData.dual_sq (A.sum
    (hermitianData.dual B))))).mp
  apply r.separate
  intro K z hz
  have hh := (r.mate_criterion _ z).mp hz
  rw [pull_comp, pull_comp _ r.mate, pull_comp, ← ForgetArrowOfTime.incoming_twice,
    ← ForgetArrowOfTime.incoming_natural, hh, hh, h K z hz]

/-- A one-way inclusion of the Boolean tests already forces equality. -/
theorem mate_of_signed {s : Decomposition hermitianData A B}
    (h : ∀ (K : Component) a b, r.rel (BoundaryTest.signed hermitianData K) a b →
      s.rel (BoundaryTest.signed hermitianData K) a b) :
    s.mate = r.mate := by
  apply r.mate_unique
  intro K z
  induction z using (BoundaryTest.signed hermitianData K).cases_asOutgoing with
  | h b a =>
    rw [← s.mate_criterion, s.valid_asOutgoing, r.valid_asOutgoing]
    exact h K a b

theorem rel_eq_iff_mate {s : Decomposition hermitianData A B} : r.rel = s.rel ↔ r.mate = s.mate := by
  constructor
  · intro h
    exact s.mate_of_signed (by rw [h]; exact fun _ _ _ hx => hx)
  · intro h
    funext p a b
    apply propext
    rw [← r.valid_asOutgoing, ← s.valid_asOutgoing, r.mate_criterion, s.mate_criterion, h]

end GluingDiagram.Decomposition

end Wormholes.Spatial.Germ.Outward
