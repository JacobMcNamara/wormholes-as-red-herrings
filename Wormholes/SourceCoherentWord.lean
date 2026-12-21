module

public import Wormholes.SourceSpaceDiagram

/-!
# Cubical resolution of an ordinary indexing category

A nonempty string of arrows has one interval coordinate between
successive arrows. Cutting at one yields two strings. At zero, compose
the adjacent pair. A diagram can be reindexed along an ordinary
functor. We also use strings of strict inequalities for descent.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Coherent

open CategoryTheory Opposite
open scoped unitInterval


universe u v u' v'
variable {C : Type u} {D : Type u'} {E : C → C → Sort v} {F : D → D → Sort v'}
  {R S : Type} {a b c : C}

inductive Word (E : C → C → Sort v) (R : Type) : C → C → Type (max u v) where
  | one {a b : C} (f : E a b) : Word E R a b
  | cons {a b c : C} (f : E a b) (t : R) (tail : Word E R b c) : Word E R a c

abbrev Product (E : C → C → Sort v) := ∀ {a b c : C}, E a b → E b c → E a c

namespace Word

def link {a b c : C} (p : Word E R a b) (s : R) (q : Word E R b c) : Word E R a c :=
  match p with
  | .one f => .cons f s q
  | .cons f t p => .cons f t (p.link s q)

def prepend (m : Product E) (f : E a b) (q : Word E R b c) : Word E R a c :=
  match q with
  | .one g => .one (m f g)
  | .cons g s q => .cons (m f g) s q

def merge {a b c : C} (m : Product E) (p : Word E R a b) (q : Word E R b c) : Word E R a c :=
  match p with
  | .one f => q.prepend m f
  | .cons f t p => .cons f t (p.merge m q)

def map {a b : C} (d : C → D) (f : ∀ {a b}, E a b → F (d a) (d b)) (r : R → S) :
    Word E R a b → Word F S (d a) (d b)
  | .one i => .one (f i)
  | .cons i t p => .cons (f i) (r t) (p.map d f r)

variable (d : C → D) (f : ∀ {a b}, E a b → F (d a) (d b)) (r : R → S)

theorem map_link (p : Word E R a b) (s : R) (q : Word E R b c) :
    (p.link s q).map d f r = (p.map d f r).link (r s) (q.map d f r) := by
  induction p with
  | one => rfl
  | cons i t p ih => simp only [link,map,ih]

theorem map_merge (m : Product E) (n : Product F)
    (h : ∀ {a b c} (i : E a b) (j : E b c), f (m i j) = n (f i) (f j))
    (p : Word E R a b) (q : Word E R b c) :
    (p.merge (E := E) m q).map d f r = (p.map d f r).merge (E := F) n (q.map d f r) := by
  induction p with
  | one i => cases q <;> simp only [merge,prepend,map,h]
  | cons i t p ih => simp only [merge,map,ih]

def eval {T : Type} [TopologicalSpace T] (p : Word E C(T, I) a b) (t : T) : Word E I a b :=
  p.map id (fun i => i) (fun k => k t)

theorem eval_map {T : Type} [TopologicalSpace T] (p : Word E C(T, I) a b) (t : T) :
    (p.map d f id).eval t = (p.eval t).map d f id := by
  induction p with
  | one => rfl
  | cons i s p ih =>
    exact congrArg (Word.cons (f i) (s t)) ih

end Word

end Wormholes.Source.Coherent
