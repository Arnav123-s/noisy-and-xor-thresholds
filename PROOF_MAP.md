# Reading the proof

Start with [the model](ParityNoise/Model/Basis.lean). Every Boolean assignment gives a real number equal to the probability of zero minus the probability of one. A positive number favors zero. Reversing the sign for targets whose desired bit is one makes a single lower bound δ work for both bits. The corresponding success probability is at least (1 + δ)/2.

In Lean, ∀ means “for every”, ∃ means “there is”, ∧ means “and”, → means “implies” in propositions and ↔ means “if and only if”. Open a theorem at a link below and read everything before the proof. The dependency report after compilation covers its complete proof term.

## Match the model to the question

| Concept | Definition | Meaning |
|---|---|---|
| Input | [`Bits`](ParityNoise/Model/Basis.lean#L15) | The same raw input can be read many times. |
| Gate gain | [`gain`](ParityNoise/Model/Basis.lean#L28) | One minus twice the flip probability. |
| Correctness | [`margin_iff`](ParityNoise/Model/Basis.lean#L105) | Signed bias equals twice the excess over a fair guess. |
| Uniformity | [`Reliable`](ParityNoise/Model/Basis.lean#L110) | One bias before the arity and target quantifiers. |
| Tree | [`Formula`](ParityNoise/Model/Basis.lean#L134) | An ordered gate has two independent subtrees conditional on the assignment. |
| Sampling | [`Formula.sample_eq`](ParityNoise/Model/Basis.lean#L166) | Summing over the gate outcomes agrees with spin recursion. |
| Public mixture | [`Hull`](ParityNoise/Model/Basis.lean#L205) | Finite binary convex joins. The wiring distribution is independent of the assignment. |
| Varying rates | [`broad`](ParityNoise/Model/Basis.lean#L130) | Upper bounds on absolute gains at individual occurrences. |
| Families | [`Supports`](ParityNoise/Model/Basis.lean#L214) | One bias over all targets in the specified family. |
| Number of inputs used | [`Essential`](ParityNoise/Model/Basis.lean#L218) | A flip of the coordinate can change the target somewhere. |
| Banks | [`Rounds`](ParityNoise/Banks/Forests.lean#L27) | Independent tree samples followed by an arbitrary allowed continuation on those samples. |
| Binding a bit | [`Net`](ParityNoise/Model/Wires.lean#L9) | A sampled wire may be used repeatedly. |
| Costed program | [`Program`](ParityNoise/Programs/Syntax.lean#L25) | The stored root must be a real gate when the program is legal. |
| Reused gate count | [`Program.shared`](ParityNoise/Programs/Syntax.lean#L40) | One charge if a stored output has two or more syntactic uses. |
| Total gate count | [`Program.size`](ParityNoise/Programs/Syntax.lean#L128) | Every primitive gate, including single-use gates. |
| Comparison program | [`Ideal`](ParityNoise/Programs/Syntax.lean#L143) | Noiseless binary steps, earlier variables and constant pins allowed. |

These agree with the formula, finite mixture, dependence and reliability conventions in [Shutty, Wootters and Hayden, v5, Definitions 2.1, 4.1, 4.3, 4.5](https://arxiv.org/pdf/1809.09748v5). The bank and costed program models are additional definitions. The circuit statement in their Theorem 2.4 is conditional on their Conjecture 5.4. This project leaves that conjecture open.

## Main arguments

| Question | Key result | How the proof works |
|---|---|---|
| What was the published rectangle? | [`open_rectangle`](ParityNoise/Wires/Separation.lean#L394) | The whole formula case fails for β < ε < 1/6 and 0 < τ < β, where β = (3 − √7)/4. |
| Can arbitrarily reliable parity gates help at the AND endpoint? | [`uniform_elimination`](ParityNoise/Bounds/Collapse.lean#L303) | Uniform approximation by scaled mixtures of signed parity characters, allowing occurrence-dependent gains. |
| Which target refutes universality? | [`inner_product_bound`](ParityNoise/Wires/Separation.lean#L342) | Correlation of mod-two inner product with each character is at most 2⁻ᵐ on 2m bits. |
| What if XOR is perfect? | [`sharp_threshold`](ParityNoise/Windows/SharpStrips.lean#L403), [`perfect_xor_families`](ParityNoise/Bounds/Collapse.lean#L330) | The binary threshold is exact. At and above the error threshold the family classification uses public mixtures of affine parities. |
| What if XOR has a fixed deficit? | [`noisy_xor_families`](ParityNoise/Bounds/Collapse.lean#L431) | Under the nonlinear gain cap and 0 < abs(t) < 1, exactly bounded essential arity survives in mixtures. |
| Does the product of the gains decide? | [`sharp_strips`](ParityNoise/Windows/SharpStrips.lean#L518), [`Alternate.product_counterexample`](ParityNoise/Windows/Alternate.lean#L181) | Sign-dependent quartic bounds give two exact regions. A fixed 28-step restoration violates global necessity. |
| Which edge is controlled by a fifth power? | [`Five.critical_exists`](ParityNoise/Fifth/Critical.lean#L35), [`Five.sharp_fifth`](ParityNoise/Fifth/SharpFifth.lean#L291) | The root is unique. Above it, a single deterministic wiring suffices even with some positive AND error. |
| Why all smaller XOR gains fail | [`Five.Critical.xor_tangent`](ParityNoise/Fifth/Tangency.lean#L173), [`Five.Critical.singleton_bound`](ParityNoise/Fifth/SharpFifth.lean#L214) | A corrected entropy bounds motion through unbounded noiseless products. Singletons out of zero rule out parity uniformly. |
| What changes with wire reuse? | [`separation`](ParityNoise/Wires/Separation.lean#L428), [`fan_two_reliable`](ParityNoise/Banks/RoundCollapse.lean#L279) | A selector and conditional majority suffice, even with fan-out two under the stronger sufficient inequality. |
| Any fixed bank count | [`fixed_round_perfect`](ParityNoise/Banks/RoundCollapse.lean#L204), [`fixed_round_noisy`](ParityNoise/Banks/RoundArity.lean#L152) | Compose the uniform estimates, with no upper bound on bank width. |
| What controls growing bank depth? | [`tree_local_bound`](ParityNoise/Bounds/Certificate.lean#L213), [`round_local_bound`](ParityNoise/Banks/Coupling.lean#L129) | A single budget at an assignment controls every possible comparison assignment. |
| What is the round complexity? | [`logarithmic_sharing`](ParityNoise/Banks/RoundBounds.lean#L199), [`concrete_upper`](ParityNoise/Banks/RoundBounds.lean#L155) | Parity requires logarithmically many rounds. For the displayed example, 67k suffice for arity at most 2ᵏ. |
| How do arbitrary programs reduce? | [`expose_shared`](ParityNoise/Bounds/Certificate.lean#L312) | Only shared samples need to be exposed. Delay all single-use computations. |
| What limits the observations? | [`observation_bound`](ParityNoise/Observations/GateLower.lean#L33) | A capped likelihood ratio potential controls average total coordinate variation under adaptive queries. |
| How many distinct outputs must be reused? | [`shared_dense_lower`](ParityNoise/Observations/GateLower.lean#L134), [`shared_parity_lower`](ParityNoise/Observations/GateLower.lean#L151) | At uniform absolute-gain caps, dense average sensitivity forces Ω(n log n) shared outputs. |
| Can this bound be met? | [`ideal_simulation`](ParityNoise/Simulation/Concentration.lean#L352), [`optimal_count`](ParityNoise/Banks/RoundBounds.lean#L238) | A first construction uses finite mixtures with memberwise cost caps. |
| Can we fix every wire beforehand? | [`Fixed.compile`](ParityNoise/Deterministic/Physical.lean#L206), [`Fixed.choose_rows`](ParityNoise/Deterministic/Selection.lean#L147), [`Fixed.fixed_gate`](ParityNoise/Deterministic/Readout.lean#L62), [`Fixed.fixed_step`](ParityNoise/Deterministic/Readout.lean#L113) | A high moment bounds the error on every pair of input bundles at once. The selected batch uses independent physical draws. |
| How is just one output read? | [`Fixed.reader`](ParityNoise/Deterministic/Readout.lean#L169), [`Fixed.simulate`](ParityNoise/Deterministic/Readout.lean#L233) | Shrink by one position per step and sum the error costs down to constant width. |
| What is the deterministic cost? | [`Fixed.Compiler`](ParityNoise/Deterministic/Compiler.lean#L33), [`Fixed.reliable_compiler`](ParityNoise/Deterministic/Compiler.lean#L84), [`Fixed.deterministic_simulation`](ParityNoise/Deterministic/Compiler.lean#L95), [`Fixed.sharp_deterministic_count`](ParityNoise/Deterministic/Compiler.lean#L111) | A single fixed circuit attains logarithmic overhead. The lower bound for parity still allows public mixtures. |

## Tests of the assumptions

- [`Fixed.Witness.projections`](ParityNoise/Deterministic/Physical.lean#L15) shows why selecting a member of a mixture can fail. [`Fixed.Witness.zero_overlap`](ParityNoise/Deterministic/Physical.lean#L24) distinguishes a tied bundle from a reliable one. [`Fixed.Witness.charged`](ParityNoise/Deterministic/Physical.lean#L34) checks both gate cost and use count.

- [`Witness.different_readings`](ParityNoise/Model/Wires.lean#L111), [`Witness.downstream_correlation`](ParityNoise/Model/Wires.lean#L129) and [`Witness.majority_substitution`](ParityNoise/Model/Wires.lean#L140) distinguish reuse from independent recomputation by exact rational values.
- [`Witness.common_output`](ParityNoise/Model/Wires.lean#L238) implements any target if all faulty AND gates share one flip and XOR is perfect. Correct one-gate marginals alone are insufficient.
- [`Witness.nonuniform_bias`](ParityNoise/Banks/Forests.lean#L166) and [`Witness.varying_rates`](ParityNoise/Bounds/Collapse.lean#L399) show what changes when the bias or the error floor can vary with arity.
- [`Witness.zero_pair`](ParityNoise/Model/Wires.lean#L317) prevents extending the bounded-arity sufficiency to completely uninformative gates. [`Witness.complementary_gate`](ParityNoise/Model/Wires.lean#L283) handles the two extreme sign violations.
- [`Five.Witness.opposed_sensitivity`](ParityNoise/Fifth/Critical.lean#L155) tests why the all-zero base point matters. [`Five.bare_entropy_fails`](ParityNoise/Fifth/Gap.lean#L275) is a strict counterexample to the uncorrected analytic weight.
- [`Net.fork_witness`](ParityNoise/Wires/Fanout.lean#L103) checks the fan-out restriction and rejects a bare alias. [`Witness.skip_counts`](ParityNoise/Programs/Syntax.lean#L87) and [`Witness.skip_effect`](ParityNoise/Programs/Syntax.lean#L99) separate a skip connection from recomputation.
- [`Witness.vanishing_atom`](ParityNoise/Banks/RoundBounds.lean#L296) and [`Witness.unrestricted_probe`](ParityNoise/Banks/RoundBounds.lean#L310) test the two restrictions on adaptive questions.
- [`Witness.weak_and_wrong`](ParityNoise/Programs/Syntax.lean#L171) demonstrates why the simulation must first calibrate weakly biased signals.

The impossibilities extend to public mixtures. The positive formula constructions for universality have deterministic wiring. The matching deterministic upper bound uses one program. The separate mixture construction bounds each individual program and leaves the public random bits unpriced.
