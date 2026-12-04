import EightTotal
import TotalGraph
import PlaneRotation
import LeanPool.K5MinorFreeChoosability.Frontier.WagnerCorollaries
import FourColor.Complete

namespace K5Total

open SimpleGraph LeanPool.K5MinorFreeChoosability PlanarTotal PlanarTotal.Closure

/-- Supply the four-colour theorem on actual finite plane graphs to Wagner's equivalence. -/
theorem fourColours {V : Type*} [Finite V] (G : SimpleGraph V) (free : CliqueMinorFree G 5) :
    G.Colorable 4 := by
  apply fourColour_iff_hadwigerFive.mp _ V G free
  intro W _ H plane
  apply PlaneRotation.vertexFour plane
  intro D _ N ok
  exact FourColor.Hypermap.fourColorable_of_no_minimalCounterExample
    (fun M => FourColor.Hypermap.not_minimalCounterExample (G:=M)
      (FourColor.redpartSound_theRedpart FourColor.reducibility)
      FourColor.exclude5 FourColor.exclude6 FourColor.exclude7 FourColor.exclude8
      FourColor.exclude9 FourColor.exclude10 FourColor.exclude11) N ok

/-- A single eight-colouring of all original vertices and unordered edges. -/
theorem eight {V : Type*} [Finite V] (G : SimpleGraph V)
    (free : CliqueMinorFree G 5) (degree : ∀ v, (G.neighborSet v).ncard ≤ 6) :
    Nonempty (TotalColouring G (Fin 8)) :=
  EightTotal.eightTotalOfFourColourable G degree (fourColours G free) free

/-- The numerical statement in the standard branch-set minor and total graph models. -/
theorem totalChromaticNumber_le_eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (free : ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G) (degree : G.maxDegree ≤ 6) :
    (Audit.totalGraph G).chromaticNumber ≤ 8 :=
  (Audit.totalChromaticBound G 8).mp (eight G (cliqueMinorFree_iff_not_isMinor.mpr free)
    ((Audit.maxDegreeIff G 6).mpr degree))

#print axioms K5Total.fourColours
#print axioms K5Total.eight
#print axioms K5Total.totalChromaticNumber_le_eight

end K5Total
