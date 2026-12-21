module

public import Wormholes.GermRegionPoints
public import Wormholes.GermFacing

/-!
# The two sides determined by a pair of maps from the common boundary

The test is local on the source of the two arrows and does not choose
a global representative. Near the gluing locus, the inverse images of the
two regions cover the neighborhood and meet precisely on the gluing locus.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Region

open Filter
open scoped Topology

open CategoryTheory Set

universe v u
variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {A B C D : Region admissibility}


def Rep.hits (p : Rep D A) (x : X D.index) : Prop :=
  ∃ y ∈ A.carrier, p.run x = some y

theorem Rep.hits_of_mem (p : Rep D A) {x : X D.index} (hx : x ∈ D.carrier) : p.hits x :=
  ⟨_,(p.point ⟨x,hx⟩).property,p.run_point ⟨x,hx⟩⟩

theorem Rep.hits_of_eq (p : Rep D A) {x : X D.index} {y : X A.index}
    (e : p.run x = some y) : p.hits x ↔ y ∈ A.carrier := by
  unfold Rep.hits
  rw [e]
  exact ⟨by rintro ⟨z,hz,h⟩; exact (Option.some.inj h).symm ▸ hz,fun h => ⟨y,h,rfl⟩⟩

theorem Rep.hits_comp (p : Rep D A) (q : Rep A B) {x : X D.index} {y : X A.index}
    (e : p.run x = some y) : (p.comp q).hits x ↔ q.hits y := by
  change (∃ z ∈ B.carrier, (p.run x).bind q.run = some z) ↔ _
  rw [e]
  rfl

def Facing (f : D ⟶ A) (g : D ⟶ B) : Prop :=
  ∀ (p : Rep D A) (q : Rep D B), mk p = f → mk q = g →
    ∀ᶠ x in 𝓝ˢ D.carrier,
      (p.hits x ∨ q.hits x) ∧ (p.hits x → q.hits x → x ∈ D.carrier)

def Pulls (f : D ⟶ A) (U : Set (X D.index)) : Prop :=
  ∀ p : Rep D A, mk p = f → ∀ᶠ x in 𝓝ˢ D.carrier, p.hits x ↔ x ∈ U

variable {f : D ⟶ A} {g : D ⟶ B}

theorem facing_of_sides (s : Sides D.carrier)
    (hf : Pulls f s.futureᶜ) (hg : Pulls g s.pastᶜ) : Facing f g := by
  intro p q ep eq
  have hs := eventually_nhdsSet_iff_forall.mpr s.local_sides
  filter_upwards [hf p ep,hg q eq,hs] with x hx hy hz
  rw [hx,hy,mem_compl_iff,mem_compl_iff]
  exact ⟨or_iff_not_imp_left.mpr fun h k => hz.2 ⟨not_not.mp h,k⟩,
    fun a b => hz.1.mpr ⟨a,b⟩⟩

theorem Facing.symm (h : Facing f g) : Facing g f := by
  intro p q ep eq
  filter_upwards [h q p eq ep] with x hx
  exact ⟨hx.1.symm,fun a b => hx.2 b a⟩

theorem facing_mk (p : Rep D A) (q : Rep D B) (h : ∀ᶠ x in 𝓝ˢ D.carrier,
    (p.hits x ∨ q.hits x) ∧ (p.hits x → q.hits x → x ∈ D.carrier)) :
    Facing (mk p) (mk q) := by
  intro a b ea eb
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  filter_upwards [mk_eq.mp ea x hx, mk_eq.mp eb x hx, eventually_nhdsSet_iff_forall.mp h x hx]
    with y ha hb hy
  unfold Rep.hits
  rw [ha,hb]
  exact hy

end Wormholes.Spatial.Germ.Region
