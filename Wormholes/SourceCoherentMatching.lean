module

public import Wormholes.SourceCoverShape

/-!
# Homotopy descent on all covering diagrams

The matching space is the space of homotopy coherent cones over
the diagram of local sections. A string of n proper refinements
carries an n-cube in the space of sections on the smallest patch.
All faces, including those involving the new cone point, are fixed.
The empty string at each patch records the local section itself.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v w b
variable {C : Type u} [Category.{v} C] {S : C}

variable (F : Diagram.{u,v,w} Cᵒᵖ) (P : Patches.{u,v,b} S)

structure Matching where
  value : ∀ i, P.Flag I i → F.obj (op (P.part i))
  continuous : ∀ i {T : Type} [TopologicalSpace T] (p : P.Flag C(T,I) i),
    Continuous (fun t => value i (p.eval t))
  cut : ∀ i j (p : P.Flag I i) (q : P.Tail I i j),
    value j (p.link 1 q) = F.run (P.restrict q) (value i p)
  zero : ∀ i j (p : P.Flag I i) (q : P.Tail I i j),
    value j (p.link 0 q) = value j (p.merge (E := P.rel) P.comp q)

namespace Matching
variable {F P}

@[ext] theorem ext {x y : Matching F P} (h : ∀ i p, x.value i p = y.value i p) : x = y := by
  cases x
  cases y
  congr
  exact funext fun i => funext (h i)

def test (x : Matching F P) (i : P.Index) (T : TopCat.{0}) (p : P.Flag C(T,I) i) :
    C(T,F.obj (op (P.part i))) := ⟨_,x.continuous i p⟩

instance topology : TopologicalSpace (Matching F P) :=
  TopologicalSpace.induced test inferInstance

variable {Y : Type*} [TopologicalSpace Y]

theorem continuous_iff (f : Y → Matching F P) :
    Continuous f ↔ ∀ i (T : TopCat.{0}) (p : P.Flag C(T,I) i),
      Continuous (fun y => (f y).test i T p) := by
  rw [topology,continuous_induced_rng,continuous_pi_iff]
  exact forall_congr' fun _ => continuous_pi_iff.trans
    (forall_congr' fun _ => continuous_pi_iff)

theorem continuous_of_family (f : Y → Matching F P)
    (h : ∀ i (T : TopCat.{0}) (p : P.Flag C(T,I) i),
      Continuous (fun z : Y × T => (f z.1).value i (p.eval z.2))) : Continuous f :=
  (continuous_iff f).mpr fun i T p => ContinuousMap.continuous_of_continuous_uncurry _ (h i T p)

theorem projection (i : P.Index) (T : TopCat.{0}) (p : P.Flag C(T,I) i) :
    Continuous (fun x : Matching F P => x.test i T p) :=
  (continuous_iff id).mp continuous_id i T p

end Matching

namespace Diagram

/-- Restriction to a cover, including all boundary comparison maps. -/
def cone (x : F.obj (op S)) : Matching F P where
  value i p := F.run (P.restrict p) x
  continuous i T _ p := by
    have h := (F.continuous (P.restrict p)).comp (continuous_id.prodMk (continuous_const (y := x)))
    apply h.congr
    intro t
    exact congrArg (fun k => F.run k x) (Word.eval_map P.vertex P.arrow p t)
  cut i j p q := by
    unfold Patches.restrict
    erw [Word.map_link]
    exact F.cut _ _ _
  zero i j p q := by
    unfold Patches.restrict
    erw [Word.map_link, Word.map_merge (F := fun a b : Cᵒᵖ => a ⟶ b)
      P.vertex P.arrow id P.comp (compose Cᵒᵖ) P.arrow_comp p q]
    exact F.zero _ _ _

def comparison : C(F.obj (op S), Matching F P) where
  toFun := F.cone P
  continuous_toFun := by
    apply Matching.continuous_of_family
    intro i T p
    have h := (F.continuous (P.restrict p)).comp
      (continuous_snd.prodMk continuous_fst)
    apply h.congr
    intro z
    exact congrArg (fun k => F.run k z.1) (Word.eval_map P.vertex P.arrow p z.2)

/-- Space-valued sheaf descent. The comparison has to be a weak
equivalence in all dimensions, with no chosen solutions of descent. -/
def IsSheaf (J : GrothendieckTopology C) : Prop :=
  ∀ {Y : C} (Q : Patches.{u,v,b} Y), Q.Covers J →
    (F.comparison Q).IsWeakHomotopyEquivalence

end Diagram
end Wormholes.Source.Coherent
