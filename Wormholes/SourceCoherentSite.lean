module

public import Wormholes.SourceCoherentMatching
public import Wormholes.SourceOpenCover

/-!
# Descent over the entire smooth site

Every sieve gives the poset of all open inclusions belonging to it.
The covering criterion is exactly the one on this diagram. Intersections
and the local inverse lemma account also for covering families of
local diffeomorphisms that are not embeddings.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w b
variable {C : Type u} [Category.{v} C] {S : C}

theorem Patches.common_mem (P : Patches.{u,v,b} S) (J : GrothendieckTopology C)
    {W : C} {f : W ⟶ S} {i j : P.Index} (k : P.Index)
    (hi : i = k ∨ P.step i k) (hj : j = k ∨ P.step j k)
    (u : W ⟶ P.part k) (e : u ≫ P.leg k = f) :
    P.common f i j ∈ J W := by
  have eq : P.common f i j = ⊤ :=
    Sieve.id_mem_iff_eq_top.mp ⟨k,hi,hj,u,e.trans (Category.id_comp _).symm⟩
  rw [eq]
  exact J.top_mem W

section

open TopologicalSpace Wormholes.Spatial.Germ
universe h
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
    {X : Spacetime.{u} smoothModel}

def opens (R : Sieve X) :
    Patches.{_,_,u} X where
  Index := {U : Opens X.space // R (X.incl U)}
  step i j := j.val < i.val
  irrefl _ := lt_irrefl _
  trans h k := lt_trans k h
  part i := X.openPart i.val
  leg i := X.incl i.val
  sub h := X.openInclusion h.le
  triangle _ := rfl

theorem opens_iff (R : Sieve X) : (opens R).Covers (Spacetime.site smoothModel) ↔
    R ∈ Spacetime.site smoothModel X := by
  let P := opens R
  constructor
  · intro h
    apply (Spacetime.mem_site_iff_opens _).mpr
    intro x
    obtain ⟨i,hi⟩ := (X.openFamily_mem_site_iff (fun i : P.Index => i.val)).mp h.cover x
    exact ⟨i.val,hi,i.property⟩
  · intro h
    constructor
    · apply (X.openFamily_mem_site_iff (fun i : P.Index => i.val)).mpr
      intro x
      obtain ⟨u,hx,hu⟩ := (Spacetime.mem_site_iff_opens _).mp h x
      exact ⟨⟨u,hu⟩,hx⟩
    · intro W i j f g e
      have ht : R (X.incl (i.val ⊓ j.val)) :=
        R.downward_closed i.property (X.openInclusion inf_le_left)
      let k : P.Index := ⟨i.val ⊓ j.val,ht⟩
      have refines (i : P.Index) (le : k.val ≤ i.val) : i = k ∨ P.step i k :=
        (eq_or_lt_of_le le).imp (fun e => Subtype.ext e.symm) id
      refine P.common_mem _ k (refines i inf_le_left) (refines j inf_le_right)
        (Spacetime.openLiftTo k.val (f ≫ P.leg i) ?_) rfl
      intro y
      refine ⟨(f y).property,?_⟩
      erw [e]
      exact (g y).property

end
end Wormholes.Source.Coherent
