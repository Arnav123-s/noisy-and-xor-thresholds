import ParityNoise.Banks.RoundBounds
import ParityNoise.Windows.Alternate
import ParityNoise.Fifth.SharpFifth
import ParityNoise.Deterministic.Compiler

/-! Public statements and their logical dependencies. -/

#check ParityNoise.decompose
#print axioms ParityNoise.decompose

#check ParityNoise.size_dependent_margin
#print axioms ParityNoise.size_dependent_margin

#check ParityNoise.Formula.cut_error
#print axioms ParityNoise.Formula.cut_error

#check ParityNoise.essential_limit
#print axioms ParityNoise.essential_limit

#check ParityNoise.Formula.cut_scale
#print axioms ParityNoise.Formula.cut_scale

#check ParityNoise.uniform_approximation
#print axioms ParityNoise.uniform_approximation

#check ParityNoise.uniform_elimination
#print axioms ParityNoise.uniform_elimination

#check ParityNoise.affine_collapse
#print axioms ParityNoise.affine_collapse

#check ParityNoise.perfect_xor_families
#print axioms ParityNoise.perfect_xor_families

#check ParityNoise.Witness.parity_tree
#print axioms ParityNoise.Witness.parity_tree

#check ParityNoise.Witness.parity_margin
#print axioms ParityNoise.Witness.parity_margin

#check ParityNoise.Witness.varying_rates
#print axioms ParityNoise.Witness.varying_rates

#check ParityNoise.bounded_necessary
#print axioms ParityNoise.bounded_necessary

#check ParityNoise.noisy_xor_families
#print axioms ParityNoise.noisy_xor_families

#check ParityNoise.all_parities
#print axioms ParityNoise.all_parities

#check ParityNoise.parity_loss
#print axioms ParityNoise.parity_loss

#check ParityNoise.Witness.different_readings
#print axioms ParityNoise.Witness.different_readings

#check ParityNoise.Witness.downstream_correlation
#print axioms ParityNoise.Witness.downstream_correlation

#check ParityNoise.Witness.majority_substitution
#print axioms ParityNoise.Witness.majority_substitution

#check ParityNoise.Witness.mixture_real
#print axioms ParityNoise.Witness.mixture_real

#check ParityNoise.Witness.zero_margin
#print axioms ParityNoise.Witness.zero_margin

#check ParityNoise.Witness.adaptive_choice
#print axioms ParityNoise.Witness.adaptive_choice

#check ParityNoise.Witness.strict_parameters
#print axioms ParityNoise.Witness.strict_parameters

#check ParityNoise.Witness.common_universal
#print axioms ParityNoise.Witness.common_universal

#check ParityNoise.Witness.common_flip_marginal
#print axioms ParityNoise.Witness.common_flip_marginal

#check ParityNoise.Witness.common_output
#print axioms ParityNoise.Witness.common_output

#check ParityNoise.Witness.exact_input_parity
#print axioms ParityNoise.Witness.exact_input_parity

#check ParityNoise.Witness.complementary_gate
#print axioms ParityNoise.Witness.complementary_gate

#check ParityNoise.Witness.zero_pair
#print axioms ParityNoise.Witness.zero_pair

#check ParityNoise.Witness.bank_witness
#print axioms ParityNoise.Witness.bank_witness

#check ParityNoise.Witness.sensitivity
#print axioms ParityNoise.Witness.sensitivity

#check ParityNoise.Witness.zero_round_bias
#print axioms ParityNoise.Witness.zero_round_bias

#check ParityNoise.Witness.zero_round_perfect
#print axioms ParityNoise.Witness.zero_round_perfect

#check ParityNoise.Witness.nonuniform_bias
#print axioms ParityNoise.Witness.nonuniform_bias

#check ParityNoise.Witness.cap_removed
#print axioms ParityNoise.Witness.cap_removed

#check ParityNoise.inner_product_bound
#print axioms ParityNoise.inner_product_bound

#check ParityNoise.affine_impossible
#print axioms ParityNoise.affine_impossible

#check ParityNoise.broad_impossible
#print axioms ParityNoise.broad_impossible

#check ParityNoise.formula_impossible
#print axioms ParityNoise.formula_impossible

#check ParityNoise.asymmetric_obstruction
#print axioms ParityNoise.asymmetric_obstruction

#check ParityNoise.open_rectangle
#print axioms ParityNoise.open_rectangle

#check ParityNoise.dag_construction
#print axioms ParityNoise.dag_construction

#check ParityNoise.dag_reliable
#print axioms ParityNoise.dag_reliable

#check ParityNoise.separation
#print axioms ParityNoise.separation

#check ParityNoise.noisy_separation
#print axioms ParityNoise.noisy_separation

#check ParityNoise.perfect_separation
#print axioms ParityNoise.perfect_separation

#check ParityNoise.Net.fork_witness
#print axioms ParityNoise.Net.fork_witness

#check ParityNoise.round_approximation
#print axioms ParityNoise.round_approximation

#check ParityNoise.fixed_round_elimination
#print axioms ParityNoise.fixed_round_elimination

#check ParityNoise.fixed_round_impossible
#print axioms ParityNoise.fixed_round_impossible

#check ParityNoise.fixed_round_perfect
#print axioms ParityNoise.fixed_round_perfect

#check ParityNoise.two_construction
#print axioms ParityNoise.two_construction

#check ParityNoise.fan_two_reliable
#print axioms ParityNoise.fan_two_reliable

#check ParityNoise.round_lower
#print axioms ParityNoise.round_lower

#check ParityNoise.round_separation
#print axioms ParityNoise.round_separation

#check ParityNoise.noisy_round_separation
#print axioms ParityNoise.noisy_round_separation

#check ParityNoise.perfect_round_separation
#print axioms ParityNoise.perfect_round_separation

#check ParityNoise.round_cost
#print axioms ParityNoise.round_cost

#check ParityNoise.round_essential_limit
#print axioms ParityNoise.round_essential_limit

#check ParityNoise.fixed_round_noisy
#print axioms ParityNoise.fixed_round_noisy

#check ParityNoise.Witness.skip_counts
#print axioms ParityNoise.Witness.skip_counts

#check ParityNoise.Witness.skip_effect
#print axioms ParityNoise.Witness.skip_effect

#check ParityNoise.Witness.skip_conditioning
#print axioms ParityNoise.Witness.skip_conditioning

#check ParityNoise.Witness.cost_witness
#print axioms ParityNoise.Witness.cost_witness

#check ParityNoise.Witness.weak_and_wrong
#print axioms ParityNoise.Witness.weak_and_wrong

#check ParityNoise.Witness.same_draw_not_fresh
#print axioms ParityNoise.Witness.same_draw_not_fresh

#check ParityNoise.ideal_parity
#print axioms ParityNoise.ideal_parity

#check ParityNoise.ideal_simulation
#print axioms ParityNoise.ideal_simulation

#check ParityNoise.charge_radius
#print axioms ParityNoise.charge_radius

#check ParityNoise.tree_local_bound
#print axioms ParityNoise.tree_local_bound

#check ParityNoise.expose_shared
#print axioms ParityNoise.expose_shared

#check ParityNoise.observation_bound
#print axioms ParityNoise.observation_bound

#check ParityNoise.shared_variation
#print axioms ParityNoise.shared_variation

#check ParityNoise.shared_dense_lower
#print axioms ParityNoise.shared_dense_lower

#check ParityNoise.shared_parity_lower
#print axioms ParityNoise.shared_parity_lower

#check ParityNoise.round_local_bound
#print axioms ParityNoise.round_local_bound

#check ParityNoise.local_fractional
#print axioms ParityNoise.local_fractional

#check ParityNoise.Layers.toRounds
#print axioms ParityNoise.Layers.toRounds

#check ParityNoise.parity_layers
#print axioms ParityNoise.parity_layers

#check ParityNoise.parity_round_upper
#print axioms ParityNoise.parity_round_upper

#check ParityNoise.concrete_upper
#print axioms ParityNoise.concrete_upper

#check ParityNoise.parity_round_lower
#print axioms ParityNoise.parity_round_lower

#check ParityNoise.logarithmic_sharing
#print axioms ParityNoise.logarithmic_sharing

#check ParityNoise.two_noise_logarithmic
#print axioms ParityNoise.two_noise_logarithmic

#check ParityNoise.parity_size_upper
#print axioms ParityNoise.parity_size_upper

#check ParityNoise.optimal_count
#print axioms ParityNoise.optimal_count

#check ParityNoise.two_noise_optimal
#print axioms ParityNoise.two_noise_optimal

#check ParityNoise.Witness.vanishing_atom
#print axioms ParityNoise.Witness.vanishing_atom

#check ParityNoise.Witness.unrestricted_probe
#print axioms ParityNoise.Witness.unrestricted_probe

#check ParityNoise.Formula.triple_response
#print axioms ParityNoise.Formula.triple_response

#check ParityNoise.Witness.tilted_boundary
#print axioms ParityNoise.Witness.tilted_boundary

#check ParityNoise.Witness.charged_inversion
#print axioms ParityNoise.Witness.charged_inversion

#check ParityNoise.Witness.alternate_rates
#print axioms ParityNoise.Witness.alternate_rates

#check ParityNoise.Formula.tilt_error
#print axioms ParityNoise.Formula.tilt_error

#check ParityNoise.encoded_all
#print axioms ParityNoise.encoded_all

#check ParityNoise.Supply.near
#print axioms ParityNoise.Supply.near

#check ParityNoise.tree_construction
#print axioms ParityNoise.tree_construction

#check ParityNoise.sharp_threshold
#print axioms ParityNoise.sharp_threshold

#check ParityNoise.product_sufficient
#print axioms ParityNoise.product_sufficient

#check ParityNoise.strip_elimination
#print axioms ParityNoise.strip_elimination

#check ParityNoise.strip_collapse
#print axioms ParityNoise.strip_collapse

#check ParityNoise.sharp_strips
#print axioms ParityNoise.sharp_strips

#check ParityNoise.Alternate.product_counterexample
#print axioms ParityNoise.Alternate.product_counterexample

#check ParityNoise.Five.critical_exists
#print axioms ParityNoise.Five.critical_exists

#check ParityNoise.Five.five_response
#print axioms ParityNoise.Five.five_response

#check ParityNoise.Five.Witness.opposed_sensitivity
#print axioms ParityNoise.Five.Witness.opposed_sensitivity

#check ParityNoise.Five.Pattern.response
#print axioms ParityNoise.Five.Pattern.response

#check ParityNoise.Five.Pattern.repeat_hole
#print axioms ParityNoise.Five.Pattern.repeat_hole

#check ParityNoise.Five.Pattern.repeat_nontrivial
#print axioms ParityNoise.Five.Pattern.repeat_nontrivial

#check ParityNoise.Five.Pattern.cost_bound
#print axioms ParityNoise.Five.Pattern.cost_bound

#check ParityNoise.Five.Lift.robust
#print axioms ParityNoise.Five.Lift.robust

#check ParityNoise.Five.robust_converse
#print axioms ParityNoise.Five.robust_converse

#check ParityNoise.Five.bare_entropy_fails
#print axioms ParityNoise.Five.bare_entropy_fails

#check ParityNoise.Five.Critical.xor_tangent
#print axioms ParityNoise.Five.Critical.xor_tangent

#check ParityNoise.Five.gate_arc
#print axioms ParityNoise.Five.gate_arc

#check ParityNoise.Five.Critical.finite_exceptions
#print axioms ParityNoise.Five.Critical.finite_exceptions

#check ParityNoise.Five.Critical.singleton_bound
#print axioms ParityNoise.Five.Critical.singleton_bound

#check ParityNoise.Five.Critical.large_parity
#print axioms ParityNoise.Five.Critical.large_parity

#check ParityNoise.Five.Critical.obstruction
#print axioms ParityNoise.Five.Critical.obstruction

#check ParityNoise.Five.sharp_fifth
#print axioms ParityNoise.Five.sharp_fifth

#check ParityNoise.Fixed.Witness.projections
#print axioms ParityNoise.Fixed.Witness.projections

#check ParityNoise.Fixed.Witness.zero_overlap
#print axioms ParityNoise.Fixed.Witness.zero_overlap

#check ParityNoise.Fixed.Witness.charged
#print axioms ParityNoise.Fixed.Witness.charged

#check ParityNoise.Fixed.compile
#print axioms ParityNoise.Fixed.compile

#check ParityNoise.Fixed.choose_scale
#print axioms ParityNoise.Fixed.choose_scale

#check ParityNoise.Fixed.choose_rows
#print axioms ParityNoise.Fixed.choose_rows

#check ParityNoise.Fixed.moment
#print axioms ParityNoise.Fixed.moment

#check ParityNoise.Fixed.fixed_gate
#print axioms ParityNoise.Fixed.fixed_gate

#check ParityNoise.Fixed.fixed_step
#print axioms ParityNoise.Fixed.fixed_step

#check ParityNoise.Fixed.reader
#print axioms ParityNoise.Fixed.reader

#check ParityNoise.Fixed.simulate
#print axioms ParityNoise.Fixed.simulate

#check ParityNoise.Fixed.compile_library
#print axioms ParityNoise.Fixed.compile_library

#check ParityNoise.Fixed.reliable_compiler
#print axioms ParityNoise.Fixed.reliable_compiler

#check ParityNoise.Fixed.deterministic_simulation
#print axioms ParityNoise.Fixed.deterministic_simulation

#check ParityNoise.Fixed.parity_deterministic
#print axioms ParityNoise.Fixed.parity_deterministic

#check ParityNoise.Fixed.sharp_deterministic_count
#print axioms ParityNoise.Fixed.sharp_deterministic_count
