module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import LeanPool.K5MinorFreeChoosability.Basic

@[expose] public section

namespace PlanarTotal.Closure

open SimpleGraph

/-- Vertex and edge colours share one palette. The line graph accounts for every pair
of distinct incident edges, and the last field accounts for both ends of every edge. -/
structure TotalColouring {V : Type*} (G : SimpleGraph V) (palette : Type*) where
  vertex : G.Coloring palette
  edge : G.lineGraph.Coloring palette
  incidence : ∀ (v : V) (e : G.edgeSet), v ∈ e.val → vertex v ≠ edge e

/-- The ordinary branch-set exclusion of the complete graph on five vertices. -/
abbrev ExcludesFive {V : Type*} (G : SimpleGraph V) : Prop :=
  LeanPool.K5MinorFreeChoosability.CliqueMinorFree G 5

/-- The first end-to-end target as a proposition, for finite graphs at any fixed universe.
The degree bound uses the number of neighbours, including graphs with isolated vertices. -/
def FirstTarget.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).ncard ≤ 6) → G.Colorable 4 → G.CliqueFree 5 →
    (ExcludesFive G) → Nonempty (TotalColouring G (Fin 8))

/-- Four-vertex-colourability supplies the ordinary K₅ exclusion. -/
theorem firstTarget_iff.{u} : FirstTarget.{u} ↔
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard ≤ 6) → G.Colorable 4 →
      (ExcludesFive G) → Nonempty (TotalColouring G (Fin 8)) := by
  constructor
  · intro solve V _ G degree colours avoid
    exact solve V G degree colours (colours.cliqueFree (by decide)) avoid
  · intro solve V _ G degree colours _ avoid
    exact solve V G degree colours avoid

#print axioms PlanarTotal.Closure.firstTarget_iff

end PlanarTotal.Closure
