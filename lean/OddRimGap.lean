module

public import Closure.FirstTarget
public import BranchTracks

@[expose] public section

namespace PlanarTotal.OddRimGap

open SimpleGraph PlanarTotal.Closure LeanPool.K5MinorFreeChoosability Fin.NatCast
variable {V : Type*} {G : SimpleGraph V}

private def last (k : Nat) (i : Fin 5) := if i.val<3 then 0 else k-2
private def index (i : Fin 5) (t : Nat) := if i.val<3 then i.val else i.val+2*t

private def close (n a b : Nat) : Prop :=
  a+1=b ∨ a+2=b ∨ b+1=a ∨ b+2=a ∨ a+1=n+b ∨ a+2=n+b ∨ b+1=n+a ∨ b+2=n+a

private theorem contacts (k : Nat) (hk : 2≤k) (i j : Fin 5) (ne : i≠j) :
    ∃ a ≤ last k i, ∃ b ≤ last k j, close (2*k+1) (index i a) (index j b) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals first
    | solve | exact ⟨0,Nat.zero_le _,0,Nat.zero_le _,by dsimp [index,close]; omega⟩
    | solve | exact ⟨0,Nat.zero_le _,last k _,le_rfl,by dsimp [last,index,close]; omega⟩
    | solve | exact ⟨last k _,le_rfl,0,Nat.zero_le _,by dsimp [last,index,close]; omega⟩

/-- In cyclic order the branch sets are the single sites 0, 1, 2,
then the odd sites from 3 onwards and the even sites from 4 onwards. -/
theorem squareMinor {k : Nat} (hk : 2≤k) (site : Fin (2*k+1) ↪ V)
    (rim : ∀ i, G.Adj (site i) (site (i+1))) (chord : ∀ i, G.Adj (site i) (site (i+2))) :
    Nonempty (CliqueMinorModel G 5) := by
  let v (a : Nat) := site (a : Fin (2*k+1))
  have one (a : Nat) : G.Adj (v a) (v (a+1)) := by simpa [v] using rim (a : Fin (2*k+1))
  have two (a : Nat) : G.Adj (v a) (v (a+2)) := by simpa [v] using chord (a : Fin (2*k+1))
  have wrap (a : Nat) : v (2*k+1+a)=v a := by simp [v]
  have edge {a b : Nat} (h : close (2*k+1) a b) : G.Adj (v a) (v b) := by
    rcases h with e|e|e|e|e|e|e|e
    · exact e ▸ one a
    · exact e ▸ two a
    · exact e ▸ (one b).symm
    · exact e ▸ (two b).symm
    · simpa only [e,wrap] using one a
    · simpa only [e,wrap] using two a
    · simpa only [e,wrap] using (one b).symm
    · simpa only [e,wrap] using (two b).symm
  have small (i : Fin 5) (t : Nat) (ht : t≤last k i) : index i t < 2*k+1 := by
    fin_cases i <;> dsimp [last,index] at * <;> omega
  apply K5Total.BranchTracks.model (last k) (fun i t => v (index i t))
  · intro i t ht
    apply edge (a := index i t) (b := index i (t+1))
    fin_cases i <;> dsimp [close,index,last] at * <;> omega
  · intro i j ne a ha b hb eq
    have eq' := congrArg Fin.val (site.injective eq)
    change index i a % (2*k+1) = index j b % (2*k+1) at eq'
    rw [Nat.mod_eq_of_lt (small i a ha),Nat.mod_eq_of_lt (small j b hb)] at eq'
    fin_cases i <;> fin_cases j <;> first | contradiction | (dsimp [index] at eq'; omega)
  · intro i j ne
    obtain ⟨a,ha,b,hb,h⟩ := contacts k hk i j ne
    exact ⟨a,ha,b,hb,edge h⟩

theorem safeSite {k : Nat} (long : 2≤k) (site : Fin (2*k+1) ↪ V)
    (rim : ∀ i, G.Adj (site i) (site (i+1))) (minorFree : ExcludesFive G) :
    ∃ i, ¬G.Adj (site i) (site (i+2)) := by
  classical
  by_contra! chord
  exact minorFree (squareMinor long site rim chord)

#print axioms PlanarTotal.OddRimGap.squareMinor
#print axioms PlanarTotal.OddRimGap.safeSite

end PlanarTotal.OddRimGap
