# Reproducing the result

## What to check first

Use [ParityNoise.lean](ParityNoise.lean) to see the list of 136 statements selected for the axiom audit. The [proof map](PROOF_MAP.md) gives the definitions and the claim associated with each result. Two simple diagnostics are the value 9/16 for fresh copies versus 1 for a shared sample, and a positive downstream covariance of 27783/65536. These let a reviewer check the intended interpretation of randomness before reading a threshold argument.

## Dependencies

- A 64-bit Python installation, version 3.11 or later, with the standard library and Git.
- The [Lean 4.19.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.19.0) with Lake and its C toolchain. The compiler commit is 6caaee842e9495688c1567e78c0e68dbb96942aa. The single line in [lean-toolchain](lean-toolchain) pins this version for Elan.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) at c44e0c8ee63ca166450922a373c7409c5d26b00b. The [package lock](lake-manifest.json) records the Git revisions of all nine external packages, including Mathlib. The script checks HEAD and tracked-file status. It requires the compiled transitive closure of the listed imports, including supporting packages.
- The Rust [Nanoda checker](https://github.com/ammkrn/nanoda_lib) shipped as **nanoda_bin** in the bin directory of [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0). Keep that compiler separate from the 4.19.0 executables. On Windows the verifier checks the executable SHA-256 `de57d9dd7f647eb57398bc3dab4dcaa1d64f961f3f49964d5455fbddc73b35a8`. The Windows release tar.zst used for the check has SHA-256 `893fde3f52b48c647e3edcf33844cbb61f8ef70fcd88e0536bfc83f29844081e`. On other systems use the corresponding release and independently check its provenance. Platform portability is unconfirmed.

No private data, earlier formalizations, additional Python libraries or precompiled project proofs are required. All supplied files are UTF-8 with LF line endings. Preserve the bytes when extracting or checking out.

## One command

Put the 4.19.0 compiler and Lake on the path. If Nanoda lives in a different directory, specify that executable with `--nanoda`. Open a terminal in the folder containing `verify.py`. With network access for pinned dependencies and a public Mathlib cache, run

```sh
python verify.py --nanoda CHECKER
```

For a local prebuilt Mathlib tree and fully offline verification, run

```sh
python verify.py --lean-bin LEAN_BIN --mathlib MATHLIB --nanoda CHECKER --out OUTPUT
```

Here LEAN_BIN is the compiler's bin directory. MATHLIB is the checkout containing its Git metadata and compiled modules. By default its support packages live under `.lake/packages` in that checkout. Pass `--deps PACKAGES` if they are in a separate Lake packages directory. CHECKER is the executable file. OUTPUT is a new or empty directory outside this project. Quote paths containing spaces. Without `--out`, a temporary directory is removed when the command ends.

The full path tested for the review is a Windows build with explicit dependencies. Run sequentially in a short directory with several GiB of free disk space. The verifier uses a single Lean worker and compiles one chapter at a time. Cold compilation and the six Nanoda runs can take substantially longer than a conventional unit test.

## What constitutes a pass

1. Check [SHA256SUMS](SHA256SUMS), copy the listed files, verify the copy and reject extra Lean files. Require the expected Git revisions and compiler version. The same process works without a Git repository at the project root.
2. Recompute the two root brackets with exact rational signs, the diagonal factorization in the quadratic field, the six polynomial certificates from values at rational interpolation points, the entropy comparisons and the 28 restoration steps. Enumerate all ordered three-gate circuits on two raw pins, with the last gate as output, AND or XOR at each step and either operand allowed to read any preceding wire. All 4,608 choices are tested on all four assignments. These tests are diagnostics. General theorems are proved in Lean.
3. Compile the 45 proof modules and the audit file with no warnings. Require that every declared theorem has a matching axiom report, using only a subset of `propext`, `Classical.choice`, `Quot.sound`. Compile a deliberately wrong replacement for the last threshold proof and require an explicit type mismatch.
4. Build the [source exporter](tools/export/Main.lean) separately with Lean 4.19.0. Enumerate all safe total declarations of every proof module, including lemmas outside the headline list, and follow their dependencies. The driver rejects a local axiom or missing root. The verifier checks the export metadata, all 136 theorem names and the axiom set in the actual stream. Compiler-generated nonlogical helpers are named and counted in the export log.
5. Ask Nanoda to check the whole stream with an explicit axiom allowlist. Then for each of ten targets change exactly one theorem body to the proof of a different proposition. Check that the type and remaining fields are unchanged. Require a definitional-equality failure in each run. Parse failures or missing executables cannot count as successful negative controls.
6. Check the package hashes again. A successful command exits zero and prints **PASS**. Any earlier exception or a run that ends before that line leaves verification incomplete.

## Evidence and limits

An output directory retains the source copy, Lean objects, module diagnostics, exact arithmetic, axiom reports, export, Nanoda diagnostics, mutation records, binary hashes and the final JSON receipt. Use the separate verification archive for the compact review evidence. A copy of the full export is sufficient for an independent kernel replay, but rebuilding from the source is necessary to check correspondence with the submitted text.

The exporter is adapted from leanprover/lean4export at 5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe. Its entry point iterates module declarations and emits the standard expression interchange format. Compiled execution helpers are omitted from the logical roots. The checker still depends on faithful serialization, the two implementations of type checking, the toolchain and the runtime platform. The source lock detects file changes relative to the listed hashes. It is not a cryptographic signature by the author.

For a quick diagnostic only, `python -I -B tools/exact.py` prints the arithmetic evidence. It does not run either kernel.

### Fixed wiring

The arithmetic suite tests conditional product laws with unequal means by enumerating all outputs, checks finite sampling with replacement, and audits the dimensions and the quadratic decoder charge. Its large example exponents are conservative existence bounds. They are checked by rational inequalities, without constructing a gigantic circuit. The Lean proof is uniform over widths. It covers a single implementation for all assignments to a given ideal program, with no public seed at evaluation time.
