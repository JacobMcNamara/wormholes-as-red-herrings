module

public import Wormholes.GermPatchDomain

/-!
# Independence of representatives for pullback

Shrink the common source domain so that the maps coincide there and
their images land in a neighborhood on which the 𝓧-structures agree.
Functoriality on open sets compares all three restrictions.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Pullbacks

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}

open TopologicalSpace
universe w
variable {sheaves : StructureSheaves X} (pullbacks : Pullbacks admissibility sheaves)

open SectionGerm

def atPatch (p : Region.Rep A B) (s : Rep (sheaves B.index) B.carrier)
    {U : Opens (X A.index)} (h : A.carrier ⊆ U) (hp : Patch admissibility U s.domain p.run) :
    Rep (sheaves A.index) A.carrier := ⟨U,h,pullbacks.pull hp s.value⟩

theorem agree {p q : Region.Rep A B} (e : p.Agree q)
    {s t : Rep (sheaves B.index) B.carrier} (a : s.Same t)
    {U V : Opens (X A.index)} (h : A.carrier ⊆ U) (k : A.carrier ⊆ V)
    (hp : Patch admissibility U s.domain p.run) (hq : Patch admissibility V t.domain q.run) :
    (pullbacks.atPatch p s h hp).Same (pullbacks.atPatch q t k hq) := by
  obtain ⟨W,hW,i,j,he⟩ := a
  obtain ⟨D,hD,hd⟩ := p.exists_patch W hW
  let E : Opens (X A.index) := ⟨interior {x | p.run x = q.run x},isOpen_interior⟩
  let M := (U ⊓ V) ⊓ (D ⊓ E)
  have hM : A.carrier ⊆ M := fun x hx =>
    ⟨⟨h hx,k hx⟩,hD hx,mem_interior_iff_mem_nhds.mpr (e x hx)⟩
  have lu : M ≤ U := inf_le_left.trans inf_le_left
  have lv : M ≤ V := inf_le_left.trans inf_le_right
  have lm : M ≤ D := inf_le_right.trans inf_le_left
  have lq : EqOn p.run q.run M := fun _ hx => interior_subset hx.2.2
  have hd' := hd.shrink lm
  refine ⟨M,hM,lu,lv,?_⟩
  change SectionGerm.res _ lu (pullbacks.pull hp s.value) = SectionGerm.res _ lv (pullbacks.pull hq t.value)
  rw [pullbacks.shrink, pullbacks.shrink]
  calc
    _ = pullbacks.pull hd' (SectionGerm.res _ i s.value) := pullbacks.enlarge hd' i s.value
    _ = pullbacks.pull hd' (SectionGerm.res _ j t.value) := congrArg (pullbacks.pull hd') he
    _ = pullbacks.pull (hd'.enlarge j) t.value := (pullbacks.enlarge hd' j t.value).symm
    _ = _ := pullbacks.congr _ _ lq _

end Wormholes.Spatial.Germ.Pullbacks
