module

public import LeanPool.K5MinorFreeChoosability.Basic
public import Mathlib.Tactic

@[expose] public section

namespace K5Total.BranchTracks

open SimpleGraph LeanPool.K5MinorFreeChoosability
variable {V : Type*} {G : SimpleGraph V}

/-- Five finite walks with disjoint vertex sets and all ten inter-set edges
give the usual complete-minor model. A walk of length zero gives a singleton. -/
theorem model (last : Fin 5 → Nat) (v : Fin 5 → Nat → V)
    (along : ∀ i t, t < last i → G.Adj (v i t) (v i (t+1)))
    (apart : ∀ i j, i ≠ j → ∀ a ≤ last i, ∀ b ≤ last j, v i a ≠ v j b)
    (touch : ∀ i j, i ≠ j → ∃ a ≤ last i, ∃ b ≤ last j, G.Adj (v i a) (v j b)) :
    Nonempty (CliqueMinorModel G 5) := by
  classical
  let B (i : Fin 5) := (Finset.range (last i+1)).image (v i)
  have mem (i : Fin 5) (x : V) : x ∈ B i ↔ ∃ t ≤ last i, v i t=x := by
    simp only [B, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  have inside (i : Fin 5) (a : Nat) (ha : a≤last i) : v i a∈B i := (mem i _).2 ⟨a,ha,rfl⟩
  let pt (i : Fin 5) (a : Nat) (h : a≤last i) : (↑(B i) : Set V) := ⟨v i a,inside i a h⟩
  have path (i : Fin 5) (a : Nat) (ha : a≤last i) :
      (G.induce (↑(B i) : Set V)).Reachable (pt i 0 (Nat.zero_le _)) (pt i a ha) := by
    induction a with
    | zero => exact Reachable.rfl
    | succ a ih =>
      have previous : a≤last i := by omega
      have step : (G.induce (↑(B i) : Set V)).Adj (pt i a previous) (pt i (a+1) ha) :=
        along i a (by omega)
      exact (ih previous).trans step.reachable
  refine ⟨⟨B,fun i => ⟨_,inside i 0 (Nat.zero_le _)⟩,?_,?_,?_⟩⟩
  · intro i
    rw [connected_iff_exists_forall_reachable]
    refine ⟨pt i 0 (Nat.zero_le _),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨a,ha,rfl⟩ := (mem i x).mp hx
    exact path i a ha
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := (mem i x).mp hx
    obtain ⟨b,hb,e⟩ := (mem j _).mp hy
    exact apart i j hij a ha b hb e.symm
  · intro i j hij
    obtain ⟨a,ha,b,hb,h⟩ := touch i j hij
    exact ⟨_,inside i a ha,_,inside j b hb,h⟩

#print axioms K5Total.BranchTracks.model

end K5Total.BranchTracks
