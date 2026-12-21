module

public import Wormholes.SourceSite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Binary open covers on the smooth site

Open submanifold inclusions are monomorphisms and their intersections
are pullbacks. For a cover by two opens the same square is a pushout,
since agreeing local diffeomorphisms glue to a local diffeomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory CategoryTheory.Limits TopologicalSpace Filter
open scoped Manifold ContDiff Topology

universe u v h

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
    {X Y : Spacetime.{u} smoothModel}

/-- A local inverse to the open inclusion gives an étale factorization. -/
def openLiftTo (U : Opens X.space) (f : Y ⟶ X) (h : ∀ y, f y ∈ U) : Y ⟶ X.openPart U where
  toFun y := ⟨f y,h y⟩
  etale y := by
    let a := (X.incl U).etale ⟨f y,h y⟩
    apply Rule.etale_congr ((f.etale y).comp smoothModel _ a.localInverse_isLocalDiffeomorphAt)
    filter_upwards [(f.continuous.tendsto y).eventually a.localInverse_eventuallyEq_right]
      with z hz
    exact Subtype.ext hz

@[simp] theorem openLiftTo_incl (U : Opens X.space) (f : Y ⟶ X) (h : ∀ y, f y ∈ U) :
    openLiftTo U f h ≫ X.incl U = f := rfl

variable (X)

instance incl_mono (U : Opens X.space) : Mono (X.incl U) where
  right_cancellation {Z} _ _ h :=
    hom_ext fun z => Subtype.ext (congrArg (fun a : Z ⟶ X => a z) h)

def openInclusion {U V : Opens X.space} (h : U ≤ V) : X.openPart U ⟶ X.openPart V :=
  openLiftTo V (X.incl U) fun x => h x.property

@[simp] theorem openInclusion_incl {U V : Opens X.space} (h : U ≤ V) :
    X.openInclusion h ≫ X.incl V = X.incl U := rfl

instance openInclusion_mono {U V : Opens X.space} (h : U ≤ V) : Mono (X.openInclusion h) where
  right_cancellation {Z} _ _ he :=
    (cancel_mono (X.incl U)).mp (congrArg (fun a : Z ⟶ X.openPart V => a ≫ X.incl V) he)

theorem openFamily_mem_site_iff {ι : Type*} (U : ι → Opens X.space) :
    Sieve.ofArrows (fun i => X.openPart (U i)) (fun i => X.incl (U i)) ∈ site smoothModel X ↔
      ∀ x : X.space, ∃ i, x ∈ U i := by
  constructor
  · intro h x
    obtain ⟨Y,f,hf,y,rfl⟩ := (mem_site_iff _).mp h x
    obtain ⟨i,g,rfl⟩ := Sieve.ofArrows.exists hf
    exact ⟨i,(g y).property⟩
  · intro h
    apply (mem_site_iff_opens _).mpr
    intro x
    obtain ⟨i,hi⟩ := h x
    exact ⟨U i,hi,Sieve.ofArrows_mk (fun j => X.openPart (U j)) (fun j => X.incl (U j)) i⟩

theorem openCover_mem_site (U : Bool → Opens X.space) (h : U false ⊔ U true = ⊤) :
    Sieve.ofArrows (fun i => X.openPart (U i)) (fun i => X.incl (U i)) ∈ site smoothModel X := by
  apply (X.openFamily_mem_site_iff U).mpr
  intro x
  have hx : x ∈ U false ⊔ U true := by rw [h]; exact Set.mem_univ _
  rcases hx with hx | hx
  · exact ⟨false,hx⟩
  · exact ⟨true,hx⟩

variable (V W : Opens X.space)

local notation "ι₁" => openInclusion X (inf_le_left : V ⊓ W ≤ V)
local notation "ι₂" => openInclusion X (inf_le_right : V ⊓ W ≤ W)

theorem openPart_square : ι₁ ≫ X.incl V = ι₂ ≫ X.incl W := rfl

theorem openPart_pullback : IsPullback ι₁ ι₂ (X.incl V) (X.incl W) := by
  let lift (s : PullbackCone (X.incl V) (X.incl W)) : s.pt ⟶ X.openPart (V ⊓ W) :=
    openLiftTo _ (s.fst ≫ X.incl V) fun y => by
      refine ⟨(s.fst y).property,?_⟩
      rw [s.condition]
      exact (s.snd y).property
  have hl (s : PullbackCone (X.incl V) (X.incl W)) : lift s ≫ ι₁ = s.fst :=
    (cancel_mono (X.incl V)).mp rfl
  have hr (s : PullbackCone (X.incl V) (X.incl W)) : lift s ≫ ι₂ = s.snd :=
    (cancel_mono (X.incl W)).mp s.condition
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk (X.openPart_square V W) lift hl hr
    fun s _ hm _ => (cancel_mono ι₁).mp (hm.trans (hl s).symm))

private theorem etale_of_restriction (k : X.space → Y.space) (f : X.openPart V ⟶ Y)
    (he : ∀ x : V, k x.val = f x) (x : X.space) (hx : x ∈ V) :
    IsLocalDiffeomorphAt smoothModel smoothModel ∞ k x := by
  let a := (X.incl V).etale ⟨x,hx⟩
  apply Rule.etale_congr (a.localInverse_isLocalDiffeomorphAt.comp smoothModel _ (f.etale _))
  filter_upwards [a.localInverse_eventuallyEq_right] with y hy
  exact (he (a.localInverse y)).symm.trans (congrArg k hy)

theorem glue_openParts (h : V ⊔ W = ⊤) (f : X.openPart V ⟶ Y) (g : X.openPart W ⟶ Y)
    (e : ι₁ ≫ f = ι₂ ≫ g) : ∃! k : X ⟶ Y, X.incl V ≫ k = f ∧ X.incl W ≫ k = g := by
  classical
  have cover (x : X.space) : x ∈ V ∨ x ∈ W := by
    change x ∈ V ⊔ W
    rw [h]
    exact Set.mem_univ _
  let a (x : X.space) := if hx : x ∈ V then f ⟨x,hx⟩ else g ⟨x,(cover x).resolve_left hx⟩
  have ha (x : V) : a x.val = f x := by
    simp only [a,dite_eq_left x.property]
  have hb (x : W) : a x.val = g x := by
    unfold a
    split
    · rename_i hx
      exact congrArg (fun k : X.openPart (V ⊓ W) ⟶ Y => k ⟨x.val,hx,x.property⟩) e
    · rfl
  let k : X ⟶ Y := ⟨a, fun x => (cover x).elim
    (X.etale_of_restriction V a f ha x) (X.etale_of_restriction W a g hb x)⟩
  refine ⟨k,⟨hom_ext ha,hom_ext hb⟩,?_⟩
  rintro l ⟨hl,hr⟩
  apply hom_ext
  intro x
  rcases cover x with hx | hx
  · exact (congrArg (fun m : X.openPart V ⟶ Y => m ⟨x,hx⟩) hl).trans (ha ⟨x,hx⟩).symm
  · exact (congrArg (fun m : X.openPart W ⟶ Y => m ⟨x,hx⟩) hr).trans (hb ⟨x,hx⟩).symm

theorem openPart_pushout (h : V ⊔ W = ⊤) : IsPushout ι₁ ι₂ (X.incl V) (X.incl W) := by
  let lift (s : PushoutCocone ι₁ ι₂) := X.glue_openParts V W h s.inl s.inr s.condition
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (X.openPart_square V W)
    (fun s => (lift s).choose) (fun s => (lift s).choose_spec.1.1)
    (fun s => (lift s).choose_spec.1.2) (fun s m l r => (lift s).choose_spec.2 m ⟨l,r⟩))

end Wormholes.Spatial.Germ.Spacetime
