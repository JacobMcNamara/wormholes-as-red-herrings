module

public import Wormholes.SourceEnrichedDescent

/-!
# Sheaf gluing of strict diagrams

For a split presheaf of categories whose objects and morphisms are
sheaves, strict diagrams of any fixed shape also form a sheaf. The
objectwise gluing provides the vertices. The sheaf condition on
morphisms supplies the arrows and detects the functor laws.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Split

open CategoryTheory Opposite

universe u v u' v' w w' t
variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Cat.{v',u'}}
  {J : GrothendieckTopology C} {T : Type w} [Category.{w'} T]
  {I : Type t} {S : C} {X : I → C} {f : ∀ i, X i ⟶ S}

local notation "R" q:arg => Cat.Hom.toFunctor (F.map (Quiver.Hom.op q))
local notation "pseudofunctor" => F.toPseudofunctor'

/-- An ordinary presheaf of diagrams of shape `T`. -/
def diagrams (F : Cᵒᵖ ⥤ Cat.{v',u'}) (T : Type w) [Category.{w'} T] :
    Cᵒᵖ ⥤ Type (max w w' u' v') where
  obj M := T ⥤ F.obj M
  map f := ↾fun s => s ⋙ (F.map f).toFunctor
  map_id M := by
    apply ConcreteCategory.hom_ext
    intro s
    change s ⋙ (F.map (𝟙 M)).toFunctor = s
    rw [F.map_id]
    rfl
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro s
    change s ⋙ (F.map (a ≫ b)).toFunctor = (s ⋙ (F.map a).toFunctor) ⋙ (F.map b).toFunctor
    rw [F.map_comp]
    rfl

variable [F.toPseudofunctor'.IsPrestack J]
  (hf : Sieve.ofArrows X f ∈ J S)
  (s : ∀ i, T ⥤ F.obj (op (X i)))
  (h : ∀ i j (W : C) (a : W ⟶ X i) (b : W ⟶ X j),
    a ≫ f i = b ≫ f j → s i ⋙ (F.map a.op).toFunctor = s j ⋙ (F.map b.op).toFunctor)

include hf in
theorem restriction_ext {x y : F.obj (op S)} {a b : x ⟶ y}
    (ha : ∀ i, (R (f i)).map a = (R (f i)).map b) : a = b :=
  ((pseudofunctor).fullyFaithfulToDescentData f hf).map_injective
    (Pseudofunctor.DescentData.hom_ext ha)

set_option backward.isDefEq.respectTransparency false in
include hf h in
theorem glue_arrow {x y : T} (p : x ⟶ y)
    (u v : F.obj (op S)) (hu : ∀ i, (R (f i)).obj u = (s i).obj x)
    (hv : ∀ i, (R (f i)).obj v = (s i).obj y) :
    ∃ a : u ⟶ v, ∀ i, (R (f i)).map a =
      eqToHom (hu i) ≫ (s i).map p ≫ eqToHom (hv i).symm := by
  let d i := eqToHom (hu i) ≫ (s i).map p ≫ eqToHom (hv i).symm
  have hm : ∃ m : ((pseudofunctor).toDescentData f).obj u ⟶ ((pseudofunctor).toDescentData f).obj v,
      ∀ i, m.hom i = d i := by
    refine ⟨⟨d,?_⟩,fun _ => rfl⟩
    intro W q i j a b ha hb
    obtain ⟨e,he⟩ := Change.strict_hom u q a b ha hb
    obtain ⟨l,hl⟩ := Change.strict_hom v q a b ha hb
    have eq := Functor.congr_hom (h i j W a b (ha.trans hb.symm)) p
    change (R a).map ((s i).map p) = _ at eq
    change (R a).map (d i) ≫ _ = _ ≫ (R b).map (d j)
    erw [he,hl]
    simp only [d,Functor.map_comp,eqToHom_map,eq,Functor.comp_map,Category.assoc,
      eqToHom_trans_assoc,eqToHom_trans]
  obtain ⟨m,hm⟩ := hm
  let ff := (pseudofunctor).fullyFaithfulToDescentData f hf
  refine ⟨ff.preimage m,fun i => ?_⟩
  exact (congrArg (fun b => Pseudofunctor.DescentData.Hom.hom b i) (ff.map_preimage m)).trans (hm i)

set_option backward.isDefEq.respectTransparency false in
include hf h in
theorem glue_diagram (ho : Presheaf.IsSheaf J (F ⋙ Cat.objects)) :
    ∃! a : T ⥤ F.obj (op S), ∀ i, a ⋙ (R (f i)) = s i := by
  have hl := (Presieve.isSheafFor_arrows_iff _ _).mp
    (((isSheaf_iff_isSheaf_of_type _ _).mp ho).isSheafFor (Presieve.ofArrows X f) hf)
  have hx (x : T) := hl (fun i => (s i).obj x)
    (fun i j W a b e => Functor.congr_obj (h i j W a b e) x)
  choose u hu using fun x => (hx x).exists
  choose d hd using fun (x y : T) (p : x ⟶ y) => glue_arrow hf s h p (u x) (u y) (hu x) (hu y)
  let a : T ⥤ F.obj (op S) := {
    obj := u
    map := fun {x y} p => d x y p
    map_id := by
      intro x
      apply restriction_ext (F := F) hf
      intro i
      simp [hd]
    map_comp := by
      intro x y z p q
      apply restriction_ext (F := F) hf
      intro i
      simp [hd] }
  refine ⟨a,fun i => CategoryTheory.Functor.ext (fun x => hu x i)
    (fun x y p => hd x y p i),?_⟩
  intro b hb
  have he (x : T) : b.obj x = a.obj x :=
    (hx x).unique (fun i => Functor.congr_obj (hb i) x) (hu x)
  refine CategoryTheory.Functor.ext he ?_
  intro x y p
  apply restriction_ext (F := F) hf
  intro i
  have e := Functor.congr_hom (hb i) p
  change (R (f i)).map (b.map p) = _ at e
  simp only [e,Functor.map_comp,eqToHom_map]
  change _ = _ ≫ (R (f i)).map (d x y p) ≫ _
  rw [hd]
  simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_trans]

/-- Sheaf gluing of diagrams of any fixed shape, with literal equality
of the restricted diagrams. -/
theorem diagrams_isSheaf (ho : Presheaf.IsSheaf J (F ⋙ Cat.objects)) :
    Presheaf.IsSheaf J (diagrams F T) := by
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro S Q hQ
  obtain ⟨I,X,f,e⟩ := Q.arrows.exists_eq_ofArrows
  have hc : Sieve.ofArrows X f ∈ J S := by
    rw [Sieve.ofArrows,← e,Sieve.generate_sieve]
    exact hQ
  rw [e,Presieve.isSheafFor_arrows_iff]
  intro s h
  exact glue_diagram hc s h ho

end Wormholes.Source.Split
