module

public import Wormholes.SourceGerm

/-!
# Representatives of maps of germs on an open neighborhood

A chart for a map of germs gives an 𝓧-preserving local diffeomorphism
on an open neighborhood of the specified subset. Shrinking the open
neighborhood gives the same germ. Restricting to a smaller subset
amounts to precomposing with the inclusion.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}

abbrev onSet (M : sources.XManifold) (K : Set M.base.space) : sources.GermRep := ⟨M,K⟩

variable {M : sources.XManifold} {K L N : Set M.base.space}
  {U V W : Opens M.base.space}

abbrev part (M : sources.XManifold) (U : Opens M.base.space) : sources.XManifold :=
  ((onSet M ∅).patch U).ambient

def enter (M : sources.XManifold) (U : Opens M.base.space) : part M U ⟶ M :=
  ((onSet M ∅).incl U).arrow

instance enter_mono (M : sources.XManifold) (U : Opens M.base.space) : Mono (enter M U) := by
  have : Mono (enter M U).base := M.base.incl_mono U
  exact mono_of_base _

def withinOpen (M : sources.XManifold) {U V : Opens M.base.space} (h : U ≤ V) :
    part M U ⟶ part M V :=
  (factor_base (enter M U) (enter M V) (M.base.openInclusion h) rfl).choose

theorem withinOpen_base (h : U ≤ V) :
    (withinOpen M h).base = M.base.openInclusion h :=
  (factor_base (enter M U) (enter M V) (M.base.openInclusion h) rfl).choose_spec.1.1

@[reassoc (attr := simp)]
theorem withinOpen_enter (h : U ≤ V) :
    withinOpen M h ≫ enter M V = enter M U :=
  (factor_base (enter M U) (enter M V) (M.base.openInclusion h) rfl).choose_spec.1.2

@[simp] theorem withinOpen_refl (M : sources.XManifold) (U : Opens M.base.space) :
    withinOpen M (le_refl U) = 𝟙 _ :=
  (cancel_mono (enter M U)).mp (by simp)

@[reassoc (attr := simp)] theorem withinOpen_comp (h : U ≤ V) (k : V ≤ W) :
    withinOpen M h ≫ withinOpen M k = withinOpen M (h.trans k) :=
  (cancel_mono (enter M W)).mp (by simp)

def enlarge (M : sources.XManifold) {K L : Set M.base.space} (h : K ⊆ L) :
    onSet M K ⟶ onSet M L := ⟨𝟙 _, fun _ hx => h hx⟩

def sub (M : sources.XManifold) {K L : Set M.base.space} (h : K ⊆ L) :
    (germs sources).obj (onSet M K) ⟶ (germs sources).obj (onSet M L) :=
  (germs sources).map (enlarge M h)

@[reassoc (attr := simp)] theorem sub_comp (h : K ⊆ L) (k : L ⊆ N) :
    sub M h ≫ sub M k = sub M (h.trans k) := by
  unfold sub
  rw [← Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext (Category.id_comp _))

@[simp] theorem sub_refl (M : sources.XManifold) (K : Set M.base.space) :
    sub M (Set.Subset.refl K) = 𝟙 _ := (germs sources).map_id _

def refineOpen (M : sources.XManifold) {K L : Set M.base.space} {U V : Opens M.base.space}
    (h : K ⊆ L) (p : U ≤ V) : (onSet M K).patch U ⟶ (onSet M L).patch V where
  arrow := withinOpen M p
  valid := by
    intro x hx
    change ((withinOpen M p).base x).val ∈ L
    rw [withinOpen_base]
    exact h hx

@[reassoc] theorem refineOpen_incl (h : K ⊆ L) (p : U ≤ V) :
    refineOpen M h p ≫ (onSet M L).incl V =
      (onSet M K).incl U ≫ enlarge M h :=
  hom_ext ((withinOpen_enter p).trans (Category.comp_id _).symm)

/-- A map and a neighborhood on which the 𝓧-preserving local diffeomorphism is defined. -/
structure Chart (M : sources.XManifold) (K : Set M.base.space) (Y : sources.GermRep) where
  dom : Opens M.base.space
  covers : K ⊆ dom
  app : part M dom ⟶ Y.ambient
  valid : ∀ x : dom, x.val ∈ K → app.base x ∈ Y.carrier

namespace Chart

variable (p : Chart M K Y)

def leg : (onSet M K).patch p.dom ⟶ Y :=
  ⟨p.app, fun x hx => p.valid x hx⟩

def germ : (germs sources).obj (onSet M K) ⟶ (germs sources).obj Y :=
  (Localization.isoOfHom (germs sources) (shrink sources) _
    ((onSet M K).incl_shrink p.dom p.covers)).inv ≫ (germs sources).map p.leg

@[reassoc] theorem incl_germ :
    (germs sources).map ((onSet M K).incl p.dom) ≫ p.germ = (germs sources).map p.leg :=
  Iso.hom_inv_id_assoc (Localization.isoOfHom (germs sources) (shrink sources) _
    ((onSet M K).incl_shrink p.dom p.covers)) _

theorem exists_rep (f : (germs sources).obj (onSet M K) ⟶ (germs sources).obj Y) :
    ∃ p : Chart M K Y, p.germ = f := by
  obtain ⟨U,h,g,e⟩ := open_representative f
  let a : Chart M K Y := ⟨U,h,g.arrow, fun _ hx => g.valid hx⟩
  let _ := shrink_iso _ ((onSet M K).incl_shrink a.dom a.covers)
  exact ⟨a,(cancel_epi ((germs sources).map ((onSet M K).incl a.dom))).mp
    (a.incl_germ.trans e.symm)⟩

def restrict (h : L ⊆ K) : Chart M L Y :=
  ⟨p.dom, h.trans p.covers, p.app, fun x hx => p.valid x (h hx)⟩

theorem restrict_germ (h : L ⊆ K) : (p.restrict h).germ = sub M h ≫ p.germ := by
  let q := p.restrict h
  let _ := shrink_iso _ ((onSet M L).incl_shrink q.dom q.covers)
  apply (cancel_epi ((germs sources).map ((onSet M L).incl q.dom))).mp
  erw [q.incl_germ, sub, ← Category.assoc, ← Functor.map_comp,
    ← refineOpen_incl (M := M) h (le_refl p.dom), Functor.map_comp, Category.assoc,
    p.incl_germ, ← Functor.map_comp]
  apply congrArg (germs sources).map
  apply hom_ext
  change p.app = withinOpen M (le_refl p.dom) ≫ p.app
  simp

end Chart

end Wormholes.Source.SmoothStack.GermRep
