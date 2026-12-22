# Verification from source

[Claim map](claims.json) · [Formal statements](report/statements.txt) · [Theorem list](targets.txt) · [Coverage](report/coverage.log) · [Build](report/build.log)

## Reading the statements

The [claim map](claims.json) associates 34 selected declarations with the corresponding passages of the paper. Its dependencies field lists related steps among the entries. For the complete types, assumptions and definitions use [statements.txt](report/statements.txt). [Checks.lean](../lean/Checks.lean) guards all 146 theorem targets.

The two main equivalences are `Fan.even_transitive_iff` and `Fan.even_component_iff`. Both quantify over finite fields with even cardinality and k ≥ 2. A vertex is a point or line with k coordinates. Adjacency uses the positive equations in Section 2. The formal predicate `Fan.Flip` interchanges the two endpoints of the zero edge. The proofs reduce transitivity to this normalized condition using both restriction and extension of component automorphisms. The definitions in [Components.lean](../lean/Fan/Components.lean) use unordered edges.

The walks in Appendix A are encoded by the first edge followed by 2r−1 further steps. A family must cover all first and last neighbours. The argument works without assuming in Lean that the walks are geodesics. The unscaled series variable in Lean is the t of Appendix A, so its bottom left entry includes a factor t.

There is no group-classification input in the Lean proof. The full group orders and structures, the lengths of the binary cycles and the negative direction in odd characteristic above dimension three are mathematical arguments in the article. The finite checks of group orders are also separate.

## Running the checks

The formalization uses Lean 4.34.1 with Mathlib pinned by [lake-manifest.json](../lean/lake-manifest.json). The commands below start in the extracted directory containing `lean/` and `validation/`. Bash 4 or later, Git, Elan, GNU coreutils, Python 3, zstd, standard build tools and a stable Rust toolchain with Cargo are needed for the full procedure. First use requires a network connection for dependencies.

~~~sh
sha256sum --strict -c SHA256SUMS
(cd lean && lake exe cache get && lake build)
(cd lean && lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean)
(cd lean && lake env lean -DautoImplicit=false -DwarningAsError=true Statements.lean) | cmp validation/report/statements.txt -
(cd lean && lake env leanchecker --fresh -v Fan)
~~~

The next commands export the proofs and run three external checkers on the same file. A final comparison also checks that the generated file matches the included compressed object after decompression.

~~~sh
bash validation/build.sh . tools
bash validation/check.sh . tools results
ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0 bash validation/model.sh tools results
(cd results && sha256sum -c ../validation/export.sha256)
zstd -dc validation/fans.ndjson.zst | cmp results/fans.ndjson -
~~~

The axiom guards check the exact reported axioms for each target. The statement comparison detects a changed printed interface. The coverage script verifies the inventory and the recorded hash identifies the exact file. The external kernels check the proof terms.

The scripts pin the revisions of [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), [con-ron](https://github.com/leanprover/con-ron/tree/204009c7a601a060ccbbfb5c823013f36bf48591), [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) and [con-leche](https://github.com/leanprover/con-leche/tree/2605918cd2ebcb897eb357b29d3a3b7f8298a31e). Let Elan choose 4.37.0 for the last checker and its [model theorem](report/model-proof.log). The project and exporter use 4.34.1. The model theorem is conditional on an instance of the checker's set theory and success of its driver. Its full type appears in the log.

## Recorded results

The [build log](report/build.log) covers a fresh build of the project modules with cached Mathlib dependencies. Replaying the imported Mathlib environment in a [fresh kernel](report/leanchecker.log) can take considerably longer than building the project from its cached dependencies. The [printed statements](report/statements.txt) identify the mathematical scope of the proofs.

The export contains the proof bodies of all 146 named targets and their dependencies. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. [Con-ron](report/con-ron.log) and [con-leche](report/con-leche.log) accepted 18,973 declarations each. The [direct check on compiled modules](report/olean.log) used the same roots. [Nanoda](report/nanoda.log) checked 20,151 declarations. The tools use different counting conventions. Con-ron is a Rust port of con-leche and shares part of its design. For context see the [Lean reference](https://lean-lang.org/doc/reference/latest/External-Kernels/).

For the negative controls, [negative.py](negative.py) replaces the proof term of `Fan.adj_point` with its type in a separate small export. All three accepted the unmodified control and rejected the change. See [con-ron](report/wrong-ron.log), [con-leche](report/wrong-leche.log) and [Nanoda](report/wrong-nano.log).

Proof checking addresses the stated formal propositions. Readers should also check that these definitions, hypotheses and quantifiers express the intended mathematical problem.
