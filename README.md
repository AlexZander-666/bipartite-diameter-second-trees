# The second largest spanning tree count for bipartite graphs of given order and diameter

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Graph definitions](lean/Domain.lean) · [Proof](lean/StrictSecond.lean) · [Audit](lean/Audit.lean)

Let d ≥ 4, w ≥ 64 and n = d + 1 + w. Consider the connected simple bipartite graphs on n vertices of diameter exactly d. Remove all graphs maximizing the number of spanning trees. Set X = ⌈w/2⌉, Y = ⌊w/2⌋, u = ⌊X/2⌋ and v = ⌈X/2⌉. The largest remaining count is

    u (v + 2) (Y + 1) (Y + 2)^X (X + 2)^Y.

The extremizers have d+1 independent layers with complete consecutive interfaces. All layers are singletons except for three consecutive layers of sizes u, Y+1 and v+2, up to reflection. Choosing the smaller wing on the left gives one unrooted class for each center from 3 to d−1. No assertion of optimality of the threshold is made.

## Reproduction

Use the Lean version pinned in [lean-toolchain](lean/lean-toolchain), Git and Python 3.11 or later. From a fresh checkout, prepare only the dependencies and run the serial verification.

~~~sh
cd lean
lake exe cache get
python3 -IB check.py kernel.log
lake env lean -j1 -DwarningAsError=true Audit.lean
~~~

With prebuilt dependencies at the commits in [the manifest](lean/lake-manifest.json), place their checkouts in lean/.lake/packages and omit the cache command. The checker requires an empty project build directory, verifies the dependency revisions, compiles the listed modules, checks the axiom output and replays each module with leanchecker. The proof has no external computational certificate. To typeset the paper, run pdflatex twice on main.tex in the paper directory.

## Statement and proof map

* P285.strictSecond proves P285.Goal285. Every graph is on Fin (d+1+w). A spanning tree is a connected acyclic spanning subgraph, counted by its edge set. The conclusion includes attainment at every position, the two equality characterizations, the upper bound after exclusion and the unrooted isomorphism criterion.
* Section 2 uses [Layers](lean/Layers.lean), [Count](lean/Count.lean), [Kirchhoff](lean/Kirchhoff.lean) and [Quotient](lean/Quotient.lean). The formal layer determinant uses a singleton first layer and permits arbitrary positive final size. It uses a block determinant and a triangular path minor.
* Section 3 uses [Split](lean/Split.lean) and [Peak](lean/Peak.lean). The formal proof compares four times H by pairing integer powers. The manuscript uses concavity of log H for the same strict gap.
* Section 4 uses [Balance](lean/Balance.lean), [Budget](lean/Budget.lean), [Peak](lean/Peak.lean), [Four](lean/Four.lean), [Outer](lean/Outer.lean) and [Window](lean/Window.lean). The estimates force the total exterior excess and the smaller outer excess to vanish.
* Section 5 uses [Profile](lean/Profile.lean), [Wings](lean/Wings.lean), [Classification](lean/Classification.lean), [Realize](lean/Realize.lean), [Reduction](lean/Reduction.lean), [Assembly](lean/Assembly.lean) and [Classes](lean/Classes.lean). Distances determine layer labels up to reversal. [DeleteLegal](lean/DeleteLegal.lean) proves the classification of legal single-edge deletions. [Interface](lean/Interface.lean) proves the edge loss formula by polynomial differentiation. [Exchange](lean/Exchange.lean) independently bounds the loss by recording the first neighbor on the tree path when exchanging edges.

## Scope and credit

The maximum and the unweighted product are due to [Xu, Damnjanović and Xu](https://arxiv.org/abs/2609.15502v1). The [triangle-free maximum theorem](https://arxiv.org/abs/2612.37954v1) concerns the top level. The result here treats the strict second level in the bipartite class.

Bowen Zuo provided the ideas, decisions and methods and coordinated the research. Xiaojuan Luo oversaw the overall research direction. AI assisted with coding and related tasks. The authors report no grant funding.

The [Apache 2.0 license](LICENSE) covers the original code. The manuscript is copyright 2026 Bowen Zuo and Xiaojuan Luo. Its rights are reserved. Dependencies retain their own licenses.
