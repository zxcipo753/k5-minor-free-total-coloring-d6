module

public import Closure.FirstTarget
public import BranchTracks

@[expose] public section

namespace PlanarTotal.Closure.FiveLinks

open SimpleGraph LeanPool.K5MinorFreeChoosability

def adjacentOn (n a b : Nat) : Bool :=
  a < n && b < n && ((a+1)%n == b || (b+1)%n == a)

/-- The first five indices run around the pentagon. The other n run
around the target cycle. Spoke i ends at target position p[i]. -/
def step (n : Nat) (p : List Nat) (a b : Nat) : Bool :=
  if a < 5 then
    if b < 5 then adjacentOn 5 a b else p[a]?.getD n == b-5
  else if b < 5 then p[b]?.getD n == a-5 else adjacentOn n (a-5) (b-5)

def commonGap (n : Nat) (p : List Nat) : Bool := (List.range 5).any fun i =>
  adjacentOn n (p[i]?.getD n) (p[(i+1)%5]?.getD n)

structure Realization {V : Type*} (G : SimpleGraph V) (n : Nat) (p : List Nat) where
  site : Nat → V
  injectiveOn : Set.InjOn site (Set.Iio (5+n))
  edge : ∀ a b, a < 5+n → b < 5+n → step n p a b = true → G.Adj (site a) (site b)

abbrev Rows := Array (List Nat)
def row (d : Rows) (i : Fin 5) := d[i.val]?.getD []
abbrev Pos (d : Rows) (i : Fin 5) := Fin (row d i).length
def vertex (d : Rows) (i : Fin 5) (a : Nat) := (row d i)[a]?.getD 99

/-- The five rows are nonempty bounded vertex walks, pairwise apart and
with a physical edge between every two rows. -/
def Good (n : Nat) (p : List Nat) (d : Rows) : Prop :=
  (∀ i, 0 < (row d i).length) ∧
  (∀ i (a : Pos d i), vertex d i a.val < 5+n) ∧
  (∀ i (a b : Pos d i), a.val+1=b.val → step n p (vertex d i a.val) (vertex d i b.val)=true) ∧
  (∀ i j, i≠j → ∀ (a : Pos d i) (b : Pos d j), vertex d i a.val ≠ vertex d j b.val) ∧
  ∀ i j, i≠j → ∃ (a : Pos d i) (b : Pos d j), step n p (vertex d i a.val) (vertex d j b.val)=true

instance (n : Nat) (p : List Nat) (d : Rows) : Decidable (Good n p d) := by
  unfold Good
  infer_instance

theorem minorOfChecked {V : Type*} {G : SimpleGraph V} {n p d}
    (R : Realization G n p) (h : Good n p d) : Nonempty (CliqueMinorModel G 5) := by
  obtain ⟨nonempty,bounds,along,apart,touch⟩ := h
  let last (i : Fin 5) := (row d i).length-1
  have lt (i : Fin 5) (a : Nat) (ha : a≤last i) : a < (row d i).length := by
    have := nonempty i
    dsimp [last] at ha
    omega
  apply K5Total.BranchTracks.model last (fun i a => R.site (vertex d i a))
  · intro i a ha
    let x : Pos d i := ⟨a,lt i a (by omega)⟩
    let y : Pos d i := ⟨a+1,lt i (a+1) (by omega)⟩
    exact R.edge _ _ (bounds i x) (bounds i y) (along i x y rfl)
  · intro i j ne a ha b hb eq
    let x : Pos d i := ⟨a,lt i a ha⟩
    let y : Pos d j := ⟨b,lt j b hb⟩
    exact apart i j ne x y (R.injectiveOn (bounds i x) (bounds j y) eq)
  · intro i j ne
    obtain ⟨x,y,xy⟩ := touch i j ne
    have hx := x.isLt
    have hy := y.isLt
    exact ⟨x.val,by dsimp [last]; omega,y.val,by dsimp [last]; omega,
      R.edge _ _ (bounds i x) (bounds j y) xy⟩

#print axioms PlanarTotal.Closure.FiveLinks.minorOfChecked

end PlanarTotal.Closure.FiveLinks
