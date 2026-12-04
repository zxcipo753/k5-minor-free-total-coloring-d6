module

public import Closure.FirstTarget
public import Mathlib.Tactic

@[expose] public section

namespace PlanarTotal.Closure.Audit

open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

/-- Adjacency of the total graph on the disjoint union of the vertices and
unordered edges. The four cases are stated directly on the original graph. -/
def conflicts : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr e => v ∈ e.val
  | .inr e, .inl v => v ∈ e.val
  | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ e.val ∧ v ∈ f.val

def totalGraph : SimpleGraph (V ⊕ G.edgeSet) where
  Adj := conflicts G
  symm.symm x y := by
    rcases x with v | e <;> rcases y with w | f
    · exact fun adj => adj.symm
    · exact id
    · exact id
    · rintro ⟨ne, v, ve, vf⟩; exact ⟨ne.symm, v, vf, ve⟩
  loopless.irrefl x := by
    cases x with
    | inl v => exact G.loopless.irrefl v
    | inr e => exact fun h => h.1 rfl

/-- For any palette, each formal total colouring gives an ordinary proper
colouring of the total graph, and restriction to the two summands works back. -/
theorem totalIff (A : Type*) :
    Nonempty (TotalColouring G A) ↔ Nonempty ((totalGraph G).Coloring A) := by
  constructor
  · rintro ⟨c⟩
    refine ⟨Coloring.mk (Sum.elim c.vertex c.edge) ?_⟩
    rintro (v | e) (w | f) adj
    · exact c.vertex.valid adj
    · exact c.incidence v f adj
    · exact (c.incidence w e adj).symm
    · exact c.edge.valid (lineGraph_adj_iff_exists.mpr adj)
  · rintro ⟨c⟩
    refine ⟨⟨Coloring.mk (fun v => c (.inl v)) ?_, Coloring.mk (fun e => c (.inr e)) ?_, ?_⟩⟩
    · intro v w h; exact c.valid (show (totalGraph G).Adj (.inl v) (.inl w) from h)
    · intro e f h; exact c.valid (show (totalGraph G).Adj (.inr e) (.inr f) from lineGraph_adj_iff_exists.mp h)
    · intro v e h; exact c.valid (show (totalGraph G).Adj (.inl v) (.inr e) from h)

theorem totalChromaticBound (k : Nat) :
    Nonempty (TotalColouring G (Fin k)) ↔ (totalGraph G).chromaticNumber ≤ k :=
  (totalIff G (Fin k)).trans chromaticNumber_le_iff_colorable.symm

theorem maxDegreeIff [Fintype V] [DecidableRel G.Adj] (k : Nat) :
    (∀ v, (G.neighborSet v).ncard ≤ k) ↔ G.maxDegree ≤ k := by
  simp only [ncard_neighborSet]
  exact ⟨G.maxDegree_le_of_forall_degree_le k, fun h v => (G.degree_le_maxDegree v).trans h⟩

#print axioms PlanarTotal.Closure.Audit.totalIff
#print axioms PlanarTotal.Closure.Audit.totalChromaticBound
#print axioms PlanarTotal.Closure.Audit.maxDegreeIff

end PlanarTotal.Closure.Audit
