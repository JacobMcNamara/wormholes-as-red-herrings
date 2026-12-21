module

public import Wormholes.SourceOpenEmbedding

/-!
# Covers by two open embeddings

The pullback of a jointly surjective pair of injective local
diffeomorphisms is also a pushout. We use the open submanifolds
given by their images and the universal property of the specified
pullback, so the result applies to any presentation of the overlap.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {L R O X : Spacetime.{u} smoothModel}

def embeddingFamily (L R : Spacetime.{u} smoothModel) (k : Bool) : Spacetime.{u} smoothModel :=
  Bool.rec L R k

def embeddingIncl (i : L ⟶ X) (j : R ⟶ X) (k : Bool) : embeddingFamily L R k ⟶ X :=
  Bool.rec i j k

theorem embeddingIncl_mono (i : L ⟶ X) (j : R ⟶ X)
    (hi : Function.Injective i.toFun) (hj : Function.Injective j.toFun) :
    ∀ k, Mono (embeddingIncl i j k) := by
  rintro (_|_)
  · exact mono_of_injective i hi
  · exact mono_of_injective j hj

theorem embedding_cover (i : L ⟶ X) (j : R ⟶ X)
    (h : ∀ x : X.space, x ∈ Set.range i.toFun ∨ x ∈ Set.range j.toFun) :
    Sieve.ofArrows (embeddingFamily L R) (embeddingIncl i j) ∈ site smoothModel X := by
  apply (mem_site_iff _).mpr
  intro x
  rcases h x with hx | hx
  · exact ⟨L,i,Sieve.ofArrows_mk (embeddingFamily L R) (embeddingIncl i j) false,hx⟩
  · exact ⟨R,j,Sieve.ofArrows_mk (embeddingFamily L R) (embeddingIncl i j) true,hx⟩

private theorem range_lift (i : L ⟶ X) (hi : Function.Injective i.toFun) :
    let V : Opens X.space := ⟨Set.range i.toFun, open_range i⟩
    ∃ a : X.openPart V ⟶ L, Epi a ∧ a ≫ i = X.incl V := by
  intro V
  obtain ⟨a,ha⟩ := lift_of_range i hi (X.incl V) (fun x => x.property)
  have surj : Function.Surjective a.toFun := by
    intro x
    refine ⟨⟨i x, Set.mem_range_self x⟩,hi ?_⟩
    exact congrArg (fun m : X.openPart V ⟶ X => m ⟨i x,Set.mem_range_self x⟩) ha
  refine ⟨a,⟨?_⟩,ha⟩
  intro Y f g e
  apply hom_ext
  intro x
  obtain ⟨z,rfl⟩ := surj x
  exact congrArg (fun m : X.openPart V ⟶ Y => m z) e

private theorem pushout_of_images {L' R' O' : Spacetime.{u} smoothModel}
    {i : L ⟶ X} {j : R ⟶ X} {p : O ⟶ L} {q : O ⟶ R}
    (sq : IsPullback p q i j) (a : L' ⟶ L) (b : R' ⟶ R) [Epi a] [Epi b]
    {p' : O' ⟶ L'} {q' : O' ⟶ R'} (po : IsPushout p' q' (a ≫ i) (b ≫ j)) :
    IsPushout p q i j := by
  have e : (p' ≫ a) ≫ i = (q' ≫ b) ≫ j := by rw [Category.assoc, Category.assoc, po.w]
  have agrees (s : PushoutCocone p q) : p' ≫ a ≫ s.inl = q' ≫ b ≫ s.inr := by
    have ht := congrArg (fun f => sq.lift _ _ e ≫ f) s.condition
    simpa only [sq.lift_fst_assoc, sq.lift_snd_assoc, Category.assoc] using ht
  let desc (s : PushoutCocone p q) := po.desc (a ≫ s.inl) (b ≫ s.inr) (agrees s)
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk sq.w desc ?_ ?_ ?_)
  · intro s
    apply (cancel_epi a).mp
    rw [← Category.assoc]
    exact po.inl_desc _ _ _
  · intro s
    apply (cancel_epi b).mp
    rw [← Category.assoc]
    exact po.inr_desc _ _ _
  · intro s m hl hr
    apply po.hom_ext
    · rw [Category.assoc,hl]
      exact (po.inl_desc _ _ _).symm
    · rw [Category.assoc,hr]
      exact (po.inr_desc _ _ _).symm

theorem embedding_pushout {i : L ⟶ X} {j : R ⟶ X} {p : O ⟶ L} {q : O ⟶ R}
    (hi : Function.Injective i.toFun) (hj : Function.Injective j.toFun)
    (h : ∀ x : X.space, x ∈ Set.range i.toFun ∨ x ∈ Set.range j.toFun)
    (sq : IsPullback p q i j) : IsPushout p q i j := by
  let V : Opens X.space := ⟨Set.range i.toFun, open_range i⟩
  let W : Opens X.space := ⟨Set.range j.toFun, open_range j⟩
  have cover : V ⊔ W = ⊤ := top_unique (fun x _ => h x)
  obtain ⟨a,ha,ea⟩ := range_lift i hi
  obtain ⟨b,hb,eb⟩ := range_lift j hj
  have po := X.openPart_pushout V W cover
  rw [← ea, ← eb] at po
  exact pushout_of_images sq a b po

end Wormholes.Spatial.Germ.Spacetime
