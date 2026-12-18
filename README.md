# Sharp formula thresholds and the cost of sharing for noisy AND and XOR

When an unreliable bit is used twice, does each use see a fresh mistake or the same sample? This Lean library proves that the answer changes the threshold for reliable Boolean computation.

## Results

An AND gate flips its answer with probability ε and an XOR gate with probability τ. Flips are independent. Inputs and constants are noiseless. Put

$$r=1-2\varepsilon,\quad t=1-2\tau,\quad R=(\sqrt7-1)/2.$$

For `0 ≤ r,t ≤ 1`, reliability means **one** positive bias δ for all arities n > 0 and all Boolean targets. A different device is allowed for each target. It must succeed with probability at least (1 + δ)/2 on **every** assignment. A public mixture chooses the entire wiring independently of the input.

- **Perfect XOR.** Formulas are universally reliable exactly for ε < (3 − √7)/4. The impossibility at equality and above extends to every XOR error in [0, 1/2]. This includes the formula case throughout the open rectangle in [Shutty, Wootters and Hayden, §9 item 3](https://arxiv.org/pdf/1809.09748v5#page=51).
- **Two strips.** If t ≥ 63/64 or (63/64)r ≤ R, the exact formula criterion is rt > R. It suffices everywhere. At r = 99/100, t = 41/50 the criterion fails but deterministic formulas achieve bias 1/8.
- **Noiseless AND.** The exact formula criterion is t > T, where T is the unique root in [0, 1] of 5T(5(1+T)/12)⁴ = 1. The supremal XOR error is approximately 0.13300548155743. For each t > T one bias works uniformly on a whole interval 1 − η ≤ r ≤ 1 with η > 0. For t ≤ T even public mixtures fail on large parity. All formula sufficiency results for universality above use deterministic wiring.
- **Sharing.** If r ≤ R, t < 1 and rt(1+2t) > 2, parity requires Ω(n log n) distinct gate outputs that are each read at least twice. All the single-use gates may be free. One deterministic circuit suffices at a fixed positive bias with O(n log n) *total* gates. In the separate model of formula banks, the number of rounds is Θ(log n). One example is (ε, τ) = (1/8, 1/128).
- **Deterministic simulation.** Whenever this pair supports all functions with a uniform positive margin by single circuits, one δ > 0 and one integer A ≥ 1 work for every ideal AND/XOR program. For N gates with N ≤ 2^k the noisy simulation has margin at least δ and costs at most AN(k+1) gates. Its wiring is fixed. The construction may have very large constants. The condition rt(1+2t) > 2 guarantees the hypothesis.

[Proof map](PROOF_MAP.md) · [Lean statements and axiom queries](ParityNoise.lean) · [Verification details](VERIFY.md)

## Run the full check

Use Python 3.11 or later, Git, Lean and Lake **4.19.0** on the command path, and the Rust executable **nanoda_bin** from the [Lean 4.35.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.35.0) on the path or selected by the environment variable NANODA. The newer distribution supplies only the independent checker. The package and the exporter build with 4.19.0.

From a clean extraction or checkout, run

```sh
python verify.py
```

This uses Lake to obtain the pinned Mathlib cache if no local checkout was supplied. For a prebuilt installation the equivalent single offline command is

```sh
python verify.py --lean-bin LEAN_BIN --mathlib MATHLIB --nanoda CHECKER --out OUTPUT
```

Replace LEAN_BIN with the directory containing the 4.19.0 executables, MATHLIB with the pinned prebuilt checkout, CHECKER with the executable itself, and OUTPUT with an unused directory outside the source tree. See [VERIFY.md](VERIFY.md) for the exact versions and the tested path.

The last line must begin with **PASS**. The script requires all 136 theorem audits, a successful independent check, ten rejected proof substitutions in Nanoda and one in Lean. A successful arithmetic-only check is insufficient. The proof uses standard Lean axioms only. No compiler execution oracle is required to establish any theorem.

## Scope and credit

The full two-parameter formula phase diagram and the general circuit conjecture in [§5.4](https://arxiv.org/pdf/1809.09748v5#page=30) remain open here. The simulation gives existence with large constants. No sharp necessity is claimed for the circuit construction. Historical priority is unconfirmed pending independent specialist review.

The common-error binary NAND threshold and the prior common-error results for [four inputs](https://github.com/Arnav123-s/four-input-noise-threshold) and [even fan-in](https://github.com/Arnav123-s/even-fan-in-noise-threshold) are prior work. Neither earlier formalization is imported.

Arnav Sinha, independent researcher. OpenAI Codex assisted with research, proof development, Lean formalization, code, checks and documentation. Released under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for exporter attribution.
