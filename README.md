# Automorphisms of the Lazebnik–Ustimenko graphs

[![Verify the article package](https://github.com/king-tero/lazebnik-ustimenko-automorphism/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/lazebnik-ustimenko-automorphism/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25534441.svg)](https://doi.org/10.5281/zenodo.25534441)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25534441`](https://doi.org/10.5281/zenodo.25534441) · **certXiv:** [certxiv:2612.00165](https://certxiv.org/abs/certxiv:2612.00165)

[Paper](automorphisms.pdf) · [LaTeX](automorphisms.tex) · [Lean](lean/Fan.lean) · [Claim map](validation/claims.json) · [Verification](validation/README.md)

Can a symmetry of D(k,q) exchange a point and a line? For k ≥ 2 the answer is yes exactly when

- q = 2, or
- k is not congruent to 3 modulo 4, or
- k = 3 and q is even.

This holds for every component as well. In all other cases these graphs are regular and edge-transitive but have two vertex orbits. For example, CD(7,4) has 2,048 vertices and all 73,728 automorphisms preserve the two sides.

## Results and provenance

Theorem 1 gives the criterion above. Appendix A gives a separate elementary proof in characteristic two. Its key step is to follow walks between fixed endpoints and compare their second vertices. It extends an idea of [Lazebnik and Viglione](https://doi.org/10.1002/jgt.10064) from dimension three. The criterion corrects the even-field clause in [Lazebnik and Wang, Proposition 41 and Theorem 42](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=40). The earlier [1995 theorem, Theorem 3.2](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/3/7714/files/2022/02/Fv22new.pdf#page=7) assumed that both parameters were even.

Theorem 2 determines the group preserving the two parts. Section 1 explains how to obtain the full group, answering [Problem 44](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds28/pdf/#page=41). [Graham](https://hexagonmath.org/2612.01430v1) established the case of odd q > 3 and k ≥ 4. The low dimensions were already known. In this paper the argument also handles the field of three elements and characteristic two. It explains why precisely five parameter pairs have extra automorphisms. [Erskine’s Table 7.1](https://oro.open.ac.uk/49440/1/Thesis_GrahameErskine.pdf#page=106) contains their previously computed orders.

## Formal scope

The Lean 4.34.1 supplement works with two copies of the functions from `Fin k` to F and the [coordinate equations](lean/Fan/Model/Graph.lean). It proves the following without any assumed classification or girth theorem.

| Entry points in the Fan namespace | What they prove |
| --- | --- |
| [even_transitive_iff and even_component_iff](lean/Fan/Classification.lean) | Exact vertex-transitivity criterion for even q, for the whole graph and for each component |
| [graph_semisymmetric and component_semisymmetric](lean/Fan/Main.lean) | Regularity, edge transitivity and failure of vertex transitivity for even q ≥ 4 and k = 7, 11, 15, … |
| [flip_three_iff](lean/Fan/Classification.lean) | The criterion in dimension three over every finite field |
| [symmetric_precision](lean/Fan/Transitive.lean) | Existence of an interchange when k is not congruent to 3 modulo 4 |
| [vertex_iff_flip and component_iff_flip](lean/Fan/Transitive.lean) | Equivalence between vertex transitivity and an automorphism interchanging the endpoints of the zero edge |

The exact orders, group structures and the exclusion of interchanges in odd characteristic for k = 7, 11, 15, … are proved in the article outside Lean. The [printed declarations](validation/report/statements.txt) give the formal hypotheses in full.

## Checking the results

Use Python 3.11 or later. The first run builds components from incidence with the standard library. To reproduce the orders in [bliss.log](validation/report/bliss.log) and [nauty.log](validation/report/nauty.log), install the two optional packages in a fresh environment. The third run covers the 34 graphs of order at most 8,192 in the 39-case list. Neither computation is an input to a proof.

~~~sh
sha256sum --strict -c SHA256SUMS
python3 -BO checks/orders.py | diff -u validation/report/vertices.log -
python3 -m pip install igraph==1.0.0 pynauty==2.8.8.1
python3 -BO checks/orders.py --bliss | diff -u validation/report/bliss.log -
python3 -BO checks/orders.py --nauty | diff -u validation/report/nauty.log -
~~~

The [verification guide](validation/README.md) gives commands for rebuilding Lean, replaying the 146 proof targets with three external checkers and running negative controls. The [workflow](.github/workflows/verify.yml) checks the files, the incidence computation, the statement map and the export inventory. Rebuilding Lean is a separate manual option.

To regenerate the paper with pdfLaTeX, Latin Modern, British Babel and the AMS packages, run

~~~sh
export SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode automorphisms.tex
done
~~~

## Citation and license

See [CITATION.cff](CITATION.cff) and the [Apache 2.0 license](LICENSE).

The author used AI in the research, Lean formalization, verification and writing of this work.
