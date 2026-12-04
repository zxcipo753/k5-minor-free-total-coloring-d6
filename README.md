# Total eight-coloring of K5-minor-free graphs of maximum degree at most six

Peiwei Wu and Qian Peng. Version 1.0.0, 5 December 2026. [Version DOI](https://doi.org/10.5281/zenodo.24837223) · [Paper (PDF)](k5-minor-free-total-coloring-d6.pdf) · [LaTeX source](k5-minor-free-total-coloring-d6.tex)

Every finite simple $K_5$-minor-free graph $G$ with maximum degree at most six has a proper total coloring with eight colors. The degree-six case, together with the known bounds in the other degree ranges, establishes the Total Coloring Conjecture for this class. [Yang and Wu](https://doi.org/10.1016/j.ejc.2022.103510) · [Kostochka](https://doi.org/10.1016/0012-365X%2895%2900286-6)

The proof extends the authors' planar argument via two explicit minor models. The first lies in the square of any odd cycle of length at least five. The second lies in a pair of disjoint cycles joined by five independent edges with incompatible cyclic orders. The table on page 2 of the paper gives all three contractions needed for the latter. [Planar proof, v1.0.3](https://doi.org/10.5281/zenodo.24836232)

## Proof and verification

The standalone Lean kernel replay has now passed for all 145 project and Wagner modules at the v1.0.0 source commit. [Complete replay transcript](verification/kernel-replay-complete.txt).

- [Numerical theorem](lean/K5Total.lean) · [Total graph definition](lean/TotalGraph.lean) · [Odd-cycle square](lean/OddRimGap.lean) · [Five-spoke models](lean/FiveSpokeModel.lean) · [Layout certificates](lean/Closure/FiveLinks.lean).
- [Scope and independent checks](verification/review.md) · [Lean declarations and kernel replay](verification/lean.txt) · [Geometry checks](verification/geometry.txt) · [Marking checks](verification/marking.txt) · [Four-color dependency check](verification/fourcolor.txt).
- The kernel-checked numerical statement has precisely the degree bound and ordinary minor exclusion as graph hypotheses. The four-color theorem and Wagner's equivalence are included in its derivation. The all-degree corollary also uses the published results cited in the paper.

The finite verifiers use only the Python standard library. Run them from the package root with Python 3.10 or later and assertions enabled.

```sh
python3 checks/verify_geometry.py
python3 checks/verify_marking.py
python3 checks/verify_examples.py
```

For the full proof use Lean 4.35.0, a built mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, Python 3.12 with NumPy, and a C compiler. Set the two paths below and put the pinned toolchain on PATH. The four-color build regenerates the original reducibility certificates. The verification driver compiles the local and Wagner modules from source, checks the reported axioms of the local exports, then replays every compiled module with `leanchecker`.

```sh
MATHLIB=/path/to/built/mathlib4
BUILD=/path/to/build-directory
python3 checks/build_fourcolor.py "$MATHLIB" "$BUILD"
FOUR="$BUILD/4ct-3db71e0a786a1f19be04c5266fe3d06fed216885"
python3 checks/verify_fourcolor_sources.py "$FOUR"
python3 checks/verify_lean.py "$MATHLIB" dependencies/wagner \
  "$FOUR/.lake/build/lib/lean" "$BUILD/k5-objects"
```

The manuscript builds with `tectonic k5-minor-free-total-coloring-d6.tex`. The release ZIP includes the paper, source package and recorded verification. The included checksum manifest covers the package files.

## Authors and software

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) is the first author. [Qian Peng](https://orcid.org/0009-0009-2486-2485) is the corresponding author, reachable at qianpeng@student.unimelb.edu.au.

Peiwei Wu and Qian Peng developed the partial edge-coloring argument in their earlier planar paper that underlies this extension. The research brief for the present paper identified the two uses of a K3,3 subdivision and asked whether excluding a K5 minor suffices in each. OpenAI Codex carried out the literature search, constructed the branch sets, adapted the Lean proofs, wrote and ran the independent certificate checks, and drafted the manuscript.

The manuscript is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The project proof code and checking scripts use the [MIT license](LICENSE). The package includes the 54 imported modules and license from the [Wagner library](https://github.com/jtraverso/planar-list-colouring/tree/5b262124ae6c99661cf1e75bd0351cc7faab80c5), and the source archive of the [four-color formalization](https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885). Both retain their original licenses.
