"""Static controls specialized to the small source grammar of this deposit.
The compiled environment, not this lexical pass, controls the axiom audit."""
from pathlib import Path
import hashlib, re
from collections import Counter
import bridge

BASE = Path(__file__).resolve().parents[1]
PIN = "cb4b2f8711f63874ebcec43d283d5d67a4368ec8"
ALLOWED = {"propext","Classical.choice","Quot.sound"}
DECISIVE = set("""
Erdos278.erdos_278.parts.i Erdos278.erdos_278_min Erdos278.erdos_278_witness
Erdos278.erdos_278.parts.i.answer Erdos278.residues CongruenceCovering.Covered
CongruenceCovering.HasNatDensity Frontier.certificate Frontier.complete Frontier.sound
Frontier.table Frontier.root_optimal Frontier.holes Frontier.witness Frontier.chosen
Frontier.value Frontier.combine_exact Frontier.same_responses_iff Frontier.prune
Frontier.tails_iff Frontier.distinct_iff Frontier.Supports.join Frontier.finite_profile_test
Frontier.reoptimized_iff Frontier.reoptimized_distinct_iff Erdos278.residues_reduced Frontier.Relabel.linear Frontier.aligned_formula Frontier.common_le
Frontier.one_hole_extension Frontier.chain Frontier.Barrier.profile_barrier Frontier.First.result
Frontier.Parity.certified_A Frontier.Parity.certified_B
Frontier.Forcing.exact_menu Frontier.Forcing.essential Frontier.Forcing.prescribed Frontier.Forcing.prime_between
Frontier.Barrier.sharp Frontier.Barrier.exact_width Frontier.Barrier.identify Frontier.Family.distinct_counts
Frontier.two_prices_iff Frontier.distinct_two_iff Frontier.Masks.counterexample Frontier.Masks.impossible
Frontier.Compact.transfer Frontier.Compact.small_improves Frontier.Compact.triangle Frontier.Compact.measure
Frontier.Compact.sparse_bound Frontier.Compact.sparse_count Frontier.Compact.generate Frontier.Compact.trials
Frontier.Compact.output_small Erdos278.short_witness Erdos278.sparse_formula Erdos278.sparse_maximum
Erdos278.sparse_witness Erdos278.short_residues Erdos278.covered_in_period Frontier.First.compact_value
Frontier.Cut.product_iff Frontier.Cut.bounds Frontier.Cut.surcharge
Frontier.Cut.center Frontier.Cut.unique_full Frontier.Cut.average_rates
Frontier.Cut.universal_iff Frontier.Cut.single_forces Frontier.Cut.probe_gcd
Frontier.Cut.Small.all_lost Frontier.Cut.Small.measured Frontier.Cut.calibrate
Frontier.root_optimal Frontier.Cut.packed Frontier.Cut.lower
Frontier.Cut.upper Frontier.Cut.tight_rates Frontier.Cut.covers_iff
Frontier.Cut.demands_iff Frontier.Cut.included Frontier.Layer.unbounded
Frontier.Layer.exact Frontier.Layer.triple Frontier.Layer.pair
Frontier.Layer.series Frontier.Layer.Large.certified Frontier.Layer.equation
Frontier.Layer.Large.data_ok Frontier.Glue.levels_iff Frontier.Glue.solvable
Frontier.Glue.extend_one Frontier.Glue.shift Frontier.Cut.cell
Frontier.Difference.decide_iff Frontier.Difference.solve Frontier.Difference.correct
Frontier.Difference.common Frontier.Difference.pivot Frontier.Glue.board_iff
Frontier.Glue.visible_lock Frontier.Glue.detect Frontier.Glue.pair_visible
Frontier.Glue.superpose Frontier.Glue.corrector Frontier.Glue.retract
Frontier.Glue.lock_necessary Frontier.Glue.constant_test Frontier.Layered.same_vectors
Frontier.Layered.made_result Frontier.Layered.covers Frontier.Layered.optimal
Frontier.Layered.local_best Frontier.Difference.agree Frontier.Difference.realization
Frontier.Glue.least_lock Frontier.Hybrid.same_vectors Frontier.Hybrid.realize
Frontier.Hybrid.lift_eq Frontier.Hybrid.layer_opt Frontier.Hybrid.compress
Frontier.Hybrid.finite_compress Frontier.Hybrid.products Frontier.Hybrid.repeats
Frontier.Compact.triangle Frontier.Compact.transfer Frontier.Compact.measure
Frontier.Hybrid.admissible Frontier.Difference.same Frontier.Hybrid.covers
Frontier.Hybrid.results Frontier.Hybrid.work Frontier.Hybrid.aggregate
Frontier.Hybrid.weighted Frontier.Hybrid.harmonic_le Frontier.Hybrid.total_edges
Frontier.Hybrid.original Frontier.Glue.Triangle.impossible Frontier.Glue.Triangle.meet_two
Frontier.Cut.fees Frontier.Cut.one_hole Frontier.Difference.tabulated_eq
Frontier.Glue.separated_iff Frontier.Layered.bound Frontier.Layered.raw_size
Frontier.Layered.criterion Frontier.Glue.tickets_iff Frontier.Layer.first_example
Frontier.Route.first_safe Frontier.Route.to_complete Frontier.Route.by_flips Frontier.Route.change
Frontier.Route.submodular Frontier.Route.rectangle Frontier.Route.gather Frontier.Route.Step Frontier.Route.score
Frontier.Tower.minimum_product Frontier.Tower.attain Frontier.Tower.full_budget Frontier.Tower.first
Frontier.Parity.different_even_after_reoptimization FCQuestion.candidate_covered
FCQuestion.candidate_density FCQuestion.candidate_maximum FCQuestion.candidate_minimum
FCQuestion.candidate_answer FCQuestion.formula FCQuestion.labels
FCQuestion.compact_formula FCQuestion.compact_maximum FCQuestion.compact_labels
Frontier.Balance.Allowed.shared Frontier.Balance.Match Frontier.Balance.Moves
Frontier.Balance.Permuted.step Frontier.Balance.ProductMin Frontier.Balance.Room.batch
Frontier.Balance.Room.full Frontier.Balance.Room.row Frontier.Balance.Scheme
Frontier.Balance.Scheme.clean Frontier.Balance.Scheme.follow Frontier.Balance.Scheme.improve
Frontier.Balance.Scheme.iterate Frontier.Balance.Shape.frame Frontier.Balance.Shape.near
Frontier.Balance.Spent.next Frontier.Balance.Wins Frontier.Balance.advance
Frontier.Balance.before Frontier.Balance.block Frontier.Balance.chart
Frontier.Balance.determine Frontier.Balance.force Frontier.Balance.force_aux
Frontier.Balance.game Frontier.Balance.literal Frontier.Balance.permute
Frontier.Balance.physical Frontier.Balance.portion Frontier.Balance.precision
Frontier.Balance.quadratic Frontier.Balance.raw_nonzero Frontier.Balance.realize
Frontier.Balance.recover_all Frontier.Balance.same Frontier.Balance.scale_order
Frontier.Balance.setup Frontier.Balance.short Frontier.Balance.start
Frontier.Balance.unique Frontier.Compact.monotone Frontier.Cut.glue
Frontier.Forcing.fit_large Frontier.Forcing.log_lattice Frontier.Packing.plenty
Frontier.Reserve.binomial Frontier.Reserve.broad Frontier.Reserve.multiplier
Frontier.Reserve.narrow Frontier.Reserve.pairs Frontier.Reserve.pool
Frontier.Reserve.removed Frontier.Reserve.short_bound Frontier.Reserve.single
Frontier.Reserve.supplies Frontier.Reserve.supply Frontier.Reserve.thin
Frontier.Reserve.tune Frontier.Seal.Characterizes Frontier.Seal.Degrees
Frontier.Seal.Extra Frontier.Seal.Extra.chain Frontier.Seal.Extra.shared
Frontier.Seal.Graph.best Frontier.Seal.Meetings Frontier.Seal.common
Frontier.Seal.decorated Frontier.Seal.detect Frontier.Seal.extend
Frontier.Seal.graphs Frontier.Seal.integer Frontier.Seal.marked
Frontier.Seal.markers Frontier.Seal.prescribe Frontier.Seal.read
Frontier.Seal.same_link Frontier.Seal.strong
Frontier.Cut.stitch_self Frontier.Frozen.Four.actual Frontier.Frozen.Four.canonical_good
Frontier.Frozen.Four.display Frontier.Frozen.Four.essential Frontier.Frozen.Four.first
Frontier.Frozen.Four.fourth Frontier.Frozen.Four.good Frontier.Frozen.Four.invariant
Frontier.Frozen.Four.last Frontier.Frozen.Four.loses Frontier.Frozen.Four.second
Frontier.Frozen.Four.shape Frontier.Frozen.Four.third Frontier.Frozen.Four.valid
Frontier.Frozen.Four.without Frontier.Frozen.arbitrary Frontier.Frozen.exact
Frontier.Frozen.integral Frontier.Frozen.probes Frontier.Frozen.read
Frontier.Frozen.squeeze Frontier.Frozen.thin Frontier.Grid.lists_realize
Frontier.Menu.Basis Frontier.Menu.basic Frontier.Menu.best
Frontier.Menu.count Frontier.Menu.criterion Frontier.Menu.drop
Frontier.Menu.exists_basis Frontier.Menu.forced Frontier.Menu.generic
Frontier.Menu.identify Frontier.Menu.minimum Frontier.Menu.must
Frontier.Menu.physical Frontier.Menu.property Frontier.Menu.radix
Frontier.Menu.reduce Frontier.Menu.retained Frontier.Menu.return_eq
Frontier.Menu.step Frontier.Menu.test Frontier.Orbit.Private
Frontier.Orbit.Tests Frontier.Orbit.atoms Frontier.Orbit.canonical
Frontier.Orbit.digit Frontier.Orbit.encode Frontier.Orbit.exact
Frontier.Orbit.extend Frontier.Orbit.factors Frontier.Orbit.fixed
Frontier.Orbit.full_case Frontier.Orbit.hear Frontier.Orbit.inevitable
Frontier.Orbit.join Frontier.Orbit.legal_threshold Frontier.Orbit.levels
Frontier.Orbit.lift Frontier.Orbit.match_iff Frontier.Orbit.motion_iff
Frontier.Orbit.order_iff Frontier.Orbit.pattern_iff Frontier.Orbit.pay_once
Frontier.Orbit.permitted Frontier.Orbit.prescribed Frontier.Orbit.prices
Frontier.Orbit.prices_once Frontier.Orbit.prime_case Frontier.Orbit.prime_motion
Frontier.Orbit.rule Frontier.Orbit.strict Frontier.Orbit.sufficient
Frontier.Orbit.surjective Frontier.Orbit.two Frontier.Orbit.two_iff
Frontier.Orbit.width Frontier.Packing.all_far Frontier.Packing.arbitrary
Frontier.Packing.batch Frontier.Packing.capacity Frontier.Packing.charge
Frontier.Packing.cover Frontier.Packing.enlarge_period Frontier.Packing.exact_sets
Frontier.Packing.from_set Frontier.Packing.gain Frontier.Packing.heaviest
Frontier.Packing.lower Frontier.Packing.mark Frontier.Packing.process
Frontier.Packing.reference Frontier.Packing.replace Frontier.Packing.simulate
Frontier.Packing.stage Frontier.Packing.top Frontier.Packing.upper
Frontier.Packing.window Frontier.Prescribe.Tags.force Frontier.Prescribe.Tags.injective
Frontier.Prescribe.Tags.separate Frontier.Prescribe.classify Frontier.Prescribe.den
Frontier.Prescribe.detect Frontier.Prescribe.graphs Frontier.Prescribe.optimal
Frontier.Prescribe.pair Frontier.Prescribe.realize Frontier.Prescribe.reduced_iff
Frontier.Prescribe.size Frontier.Prescribe.universal Frontier.Relabel.bijection
Frontier.Relabel.extract Frontier.Relabel.force Frontier.Relabel.pair_test
Frontier.Relabel.pay Frontier.Relabel.point Frontier.observe_glue
Frontier.shift_left Frontier.split_invoice
Erdos278.lp_certificate Erdos278.lp_maximum Erdos278.lp_residues
Erdos278.ray_agrees Erdos278.ray_answer Erdos278.ray_certificate
Erdos278.ray_holes Erdos278.ray_maximum Erdos278.ray_residues
Erdos278.ray_witness FCQuestion.ray_formula FCQuestion.ray_labels
FCQuestion.ray_maximum Frontier.Alternative.closed Frontier.Alternative.grow
Frontier.Alternative.iff_mix Frontier.Alternative.integral Frontier.Alternative.lift
Frontier.Alternative.upper Frontier.Alternative.witness Frontier.Backtrack.adjust
Frontier.Backtrack.adjust_pack Frontier.Backtrack.ask Frontier.Backtrack.back
Frontier.Backtrack.best Frontier.Backtrack.build Frontier.Backtrack.construct
Frontier.Backtrack.cost Frontier.Backtrack.crosscheck Frontier.Backtrack.done
Frontier.Backtrack.entry Frontier.Backtrack.exists_reply Frontier.Backtrack.finish
Frontier.Backtrack.finite_change Frontier.Backtrack.fits Frontier.Backtrack.leaf
Frontier.Backtrack.member Frontier.Backtrack.motions Frontier.Backtrack.optimal
Frontier.Backtrack.origin Frontier.Backtrack.padded Frontier.Backtrack.replay
Frontier.Backtrack.replay_eq Frontier.Backtrack.replied Frontier.Backtrack.reply
Frontier.Backtrack.respond Frontier.Backtrack.seed Frontier.Backtrack.turn
Frontier.Backtrack.turn_eq Frontier.Backtrack.witness Frontier.Counter.cheaper
Frontier.Counter.combined Frontier.Counter.gap Frontier.Counter.large_u
Frontier.Counter.large_z Frontier.Counter.point Frontier.Hybrid.agrees
Frontier.Hybrid.liftLow Frontier.Menu.minimum Frontier.Menu.must
Frontier.Menu.property Frontier.Orbit.lift Frontier.Orbit.motion_iff
Frontier.Partial.Pass Frontier.Partial.Pull Frontier.Partial.adequate
Frontier.Partial.injection Frontier.PriceLe.many Frontier.Rays.adequate
Frontier.Rays.backed Frontier.Rays.basis Frontier.Rays.bound
Frontier.Rays.budget Frontier.Rays.candidates Frontier.Rays.check
Frontier.Rays.count_checks Frontier.Rays.cross Frontier.Rays.deletion
Frontier.Rays.demand Frontier.Rays.empty Frontier.Rays.exact_scale
Frontier.Rays.extend Frontier.Rays.filterOne Frontier.Rays.find_pair
Frontier.Rays.finite Frontier.Rays.fuse Frontier.Rays.fuse_size
Frontier.Rays.grid Frontier.Rays.integral Frontier.Rays.legal
Frontier.Rays.minimum Frontier.Rays.no_worse Frontier.Rays.number
Frontier.Rays.numeric Frontier.Rays.obeys Frontier.Rays.one
Frontier.Rays.output Frontier.Rays.output_size Frontier.Rays.passes
Frontier.Rays.point Frontier.Rays.ratio Frontier.Rays.raw
Frontier.Rays.recovery Frontier.Rays.repair_scaled Frontier.Rays.screen
Frontier.Rays.seek Frontier.Rays.size Frontier.Rays.solve
Frontier.Rays.steps Frontier.Rays.substituting Frontier.Rays.swept
Frontier.Rays.test Frontier.Rays.transfer Frontier.Relabel.load
Frontier.Relabel.pay Frontier.Relax.basis Frontier.Relax.covers
Frontier.Relax.mixed Frontier.Relax.present Frontier.Relax.realize
Frontier.Relax.recognize Frontier.Relax.recovery Frontier.Relax.repair
Frontier.Relax.repair_trim Frontier.Relax.replaceable Frontier.Relax.restore
Frontier.Relax.retrieve Frontier.Relax.rule Frontier.Relax.splice
Frontier.Tariff.Selected Frontier.Tariff.actual Frontier.Tariff.bank
Frontier.Tariff.certificate Frontier.Tariff.collect Frontier.Tariff.count
Frontier.Tariff.iff_exact Frontier.Tariff.load_bound Frontier.Tariff.lower
Frontier.Tariff.optimum Frontier.Tariff.pick Frontier.Tariff.rational
Frontier.Tariff.realize Frontier.Tariff.recover Frontier.Tariff.tariff
Frontier.Tariff.weak Frontier.combine Frontier.combine_exact
Frontier.lift_complement Frontier.limits Frontier.observe_glue
Frontier.reduce_iff Frontier.root_optimal Frontier.shift_left
Frontier.tally_complement
Erdos278.frequency_agrees Erdos278.frequency_answer Erdos278.frequency_certificate
Erdos278.frequency_holes Erdos278.frequency_maximum Erdos278.frequency_residues
Erdos278.frequency_witness FCQuestion.closed_formula FCQuestion.frequency_formula
FCQuestion.frequency_labels FCQuestion.frequency_maximum FCQuestion.many_values
Frontier.Abundant.answer Frontier.Abundant.antichain Frontier.Abundant.assign
Frontier.Abundant.attained_minimal Frontier.Abundant.below Frontier.Abundant.columns
Frontier.Abundant.complete Frontier.Abundant.correct Frontier.Abundant.count
Frontier.Abundant.decode Frontier.Abundant.frame Frontier.Abundant.group
Frontier.Abundant.height Frontier.Abundant.holes Frontier.Abundant.isolate
Frontier.Abundant.label Frontier.Abundant.lift_ratio Frontier.Abundant.longRows
Frontier.Abundant.margin Frontier.Abundant.minimal Frontier.Abundant.no_cover
Frontier.Abundant.number_densities Frontier.Abundant.optimalGraph Frontier.Abundant.ranked
Frontier.Abundant.ratio Frontier.Abundant.read_back Frontier.Abundant.read_off
Frontier.Abundant.read_word Frontier.Abundant.recognize Frontier.Abundant.recover_d
Frontier.Abundant.reduced Frontier.Abundant.residue Frontier.Abundant.residues
Frontier.Abundant.same_value Frontier.Abundant.separation Frontier.Abundant.shared
Frontier.Abundant.small_loss Frontier.Abundant.strong Frontier.Abundant.union_bound
Frontier.Alternative.integral Frontier.Anchor.Single.frame Frontier.Anchor.adequate
Frontier.Anchor.classify Frontier.Anchor.closed Frontier.Anchor.correction
Frontier.Anchor.distribute Frontier.Anchor.equality Frontier.Anchor.exchange
Frontier.Anchor.faces Frontier.Anchor.failure Frontier.Anchor.formula
Frontier.Anchor.improve Frontier.Anchor.letter Frontier.Anchor.low
Frontier.Anchor.marked Frontier.Anchor.maximum Frontier.Anchor.meeting
Frontier.Anchor.plain Frontier.Anchor.prices Frontier.Anchor.product
Frontier.Anchor.reserve Frontier.Anchor.separated Frontier.Anchor.sheet
Frontier.Anchor.strict Frontier.Anchor.sufficient Frontier.Anchor.threshold
Frontier.Anchor.unary Frontier.Anchor.unequal Frontier.Anchor.value
Frontier.Anchor.winner Frontier.Backtrack.adjust Frontier.Backtrack.finish
Frontier.Backtrack.motions Frontier.Backtrack.replay Frontier.Backtrack.reply
Frontier.Backtrack.turn Frontier.Barrier.identify Frontier.Barrier.many
Frontier.Compact.monotone Frontier.Frequency.Constraint Frontier.Frequency.Equation
Frontier.Frequency.Matrix Frontier.Frequency.blend Frontier.Frequency.blend_size
Frontier.Frequency.bound Frontier.Frequency.build Frontier.Frequency.choices
Frontier.Frequency.compute Frontier.Frequency.construct Frontier.Frequency.cost
Frontier.Frequency.count Frontier.Frequency.covers Frontier.Frequency.crosscheck
Frontier.Frequency.encoded Frontier.Frequency.exists_law Frontier.Frequency.exists_reply
Frontier.Frequency.family Frontier.Frequency.form_row Frontier.Frequency.integrity
Frontier.Frequency.join Frontier.Frequency.list Frontier.Frequency.minimum
Frontier.Frequency.optimal Frontier.Frequency.possible Frontier.Frequency.prepare
Frontier.Frequency.prepared Frontier.Frequency.ready Frontier.Frequency.recovery
Frontier.Frequency.replace Frontier.Frequency.replied Frontier.Frequency.request
Frontier.Frequency.respond Frontier.Frequency.return_pair Frontier.Frequency.root
Frontier.Frequency.select Frontier.Frequency.size Frontier.Frequency.solutions
Frontier.Frequency.solve Frontier.Frequency.solved Frontier.Frequency.stage
Frontier.Frequency.start Frontier.Frequency.stored Frontier.Frequency.system
Frontier.Frequency.trials Frontier.Frequency.unscale Frontier.Frequency.view
Frontier.Frequency.witness Frontier.Hybrid.liftLow Frontier.Menu.minimum
Frontier.Menu.must Frontier.Menu.property Frontier.Orbit.factors
Frontier.Orbit.hear Frontier.Orbit.lift Frontier.PriceLe.many
Frontier.Rays.candidates Frontier.Rays.check Frontier.Rays.cross
Frontier.Rays.deletion Frontier.Rays.steps Frontier.Rays.sweep
Frontier.Rays.thin Frontier.Scale.Bracket.capacity Frontier.Scale.Design.example
Frontier.Scale.Design.free Frontier.Scale.Design.groups Frontier.Scale.Design.inj
Frontier.Scale.Design.large Frontier.Scale.Design.length Frontier.Scale.Design.low_bits
Frontier.Scale.Design.many_values Frontier.Scale.Design.margin Frontier.Scale.Design.privatePart
Frontier.Scale.Design.recognized Frontier.Scale.Design.upper_length Frontier.Scale.Example
Frontier.Scale.bits Frontier.Scale.bracket Frontier.Scale.construct
Frontier.Scale.enough Frontier.Scale.factors Frontier.Scale.pool
Frontier.Scale.separation Frontier.Scale.supply Frontier.Tariff.bank
Frontier.Tariff.certificate Frontier.combine Frontier.lift_complement
Frontier.limits Frontier.period Frontier.rest
Frontier.root_optimal Frontier.tally_complement
Erdos278.column_agrees Erdos278.column_bound Erdos278.column_maximum
Erdos278.column_residues Erdos278.column_value Erdos278.column_witness
FCQuestion.column_bound FCQuestion.column_formula FCQuestion.column_labels
FCQuestion.column_maximum FCQuestion.column_tree FCQuestion.pair_tests
FCQuestion.range_gap FCQuestion.range_ratio FCQuestion.range_square
Frontier.Peel.Beats Frontier.Peel.Bounded Frontier.Peel.Dominates
Frontier.Peel.Earlier Frontier.Peel.Edges Frontier.Peel.Pairwise
Frontier.Peel.PlanOk Frontier.Peel.Rich Frontier.Peel.Rough
Frontier.Peel.Simple Frontier.Peel.Stage Frontier.Peel.Universal
Frontier.Peel.active Frontier.Peel.active_simple Frontier.Peel.aligned
Frontier.Peel.all_colors Frontier.Peel.all_samples Frontier.Peel.append
Frontier.Peel.attained Frontier.Peel.basis Frontier.Peel.batch_fuel
Frontier.Peel.batch_weight Frontier.Peel.beats_join Frontier.Peel.below
Frontier.Peel.bit_lower Frontier.Peel.block_price Frontier.Peel.bracket_lower
Frontier.Peel.bracket_upper Frontier.Peel.candidates Frontier.Peel.candidates_size
Frontier.Peel.capBits Frontier.Peel.charge Frontier.Peel.choices
Frontier.Peel.choices_cover Frontier.Peel.choices_mem Frontier.Peel.choices_size
Frontier.Peel.colors Frontier.Peel.colors_cover Frontier.Peel.colors_mem
Frontier.Peel.colors_size Frontier.Peel.columns Frontier.Peel.columns_cover
Frontier.Peel.columns_size Frontier.Peel.common_power Frontier.Peel.compressed
Frontier.Peel.contains Frontier.Peel.contains_values Frontier.Peel.covered
Frontier.Peel.criterion Frontier.Peel.cutoff Frontier.Peel.cutoff_count
Frontier.Peel.cutoff_pos Frontier.Peel.decode Frontier.Peel.density
Frontier.Peel.density_bound Frontier.Peel.depth Frontier.Peel.digit_cover
Frontier.Peel.digits Frontier.Peel.digitsPerRow Frontier.Peel.dominate
Frontier.Peel.dominates_area Frontier.Peel.each_value Frontier.Peel.exact_count
Frontier.Peel.exponent Frontier.Peel.expose Frontier.Peel.extend
Frontier.Peel.finish Frontier.Peel.finish_spec Frontier.Peel.finishing
Frontier.Peel.first Frontier.Peel.fits Frontier.Peel.flat_bound
Frontier.Peel.flat_fuel Frontier.Peel.fraction Frontier.Peel.free
Frontier.Peel.fuel Frontier.Peel.fuel_bound Frontier.Peel.graph
Frontier.Peel.greatest Frontier.Peel.grid Frontier.Peel.grid_spec
Frontier.Peel.heavy Frontier.Peel.height Frontier.Peel.identified
Frontier.Peel.implements Frontier.Peel.improve Frontier.Peel.incidences
Frontier.Peel.initial Frontier.Peel.join Frontier.Peel.joint
Frontier.Peel.keep Frontier.Peel.keys Frontier.Peel.labels
Frontier.Peel.last_tip Frontier.Peel.layouts Frontier.Peel.layouts_cover
Frontier.Peel.layouts_size Frontier.Peel.letter_price Frontier.Peel.light
Frontier.Peel.local_cost Frontier.Peel.lookup Frontier.Peel.lookup_spec
Frontier.Peel.lower Frontier.Peel.mark_count Frontier.Peel.mark_meeting
Frontier.Peel.mem_graph Frontier.Peel.mem_near Frontier.Peel.mem_remain
Frontier.Peel.mem_sep Frontier.Peel.menu Frontier.Peel.minimum_size
Frontier.Peel.near Frontier.Peel.necessary Frontier.Peel.once
Frontier.Peel.options Frontier.Peel.options_cover Frontier.Peel.options_size
Frontier.Peel.order Frontier.Peel.overlap Frontier.Peel.overlap_aux
Frontier.Peel.overlap_of_le Frontier.Peel.paint Frontier.Peel.painted
Frontier.Peel.pairs Frontier.Peel.payment Frontier.Peel.payment_bound
Frontier.Peel.planned Frontier.Peel.primes_above Frontier.Peel.project_prefix
Frontier.Peel.radix Frontier.Peel.radix_lt Frontier.Peel.radix_pos
Frontier.Peel.rank Frontier.Peel.rank_beats Frontier.Peel.raw
Frontier.Peel.raw_covers Frontier.Peel.raw_mem Frontier.Peel.raw_size
Frontier.Peel.read Frontier.Peel.recover Frontier.Peel.reduced
Frontier.Peel.remain Frontier.Peel.remain_digit Frontier.Peel.represented
Frontier.Peel.residual_budget Frontier.Peel.residual_pair Frontier.Peel.residual_pos
Frontier.Peel.residual_val Frontier.Peel.rest_next Frontier.Peel.rev
Frontier.Peel.rich_extension Frontier.Peel.row_lower Frontier.Peel.same_prefix
Frontier.Peel.sample_density Frontier.Peel.samples Frontier.Peel.scale
Frontier.Peel.schedule Frontier.Peel.separate_best Frontier.Peel.separated
Frontier.Peel.sharp Frontier.Peel.shortest Frontier.Peel.simpler
Frontier.Peel.slots Frontier.Peel.spare Frontier.Peel.spent
Frontier.Peel.split_radix Frontier.Peel.square_bound Frontier.Peel.stages
Frontier.Peel.start Frontier.Peel.step Frontier.Peel.stripped
Frontier.Peel.sub Frontier.Peel.suffices_all Frontier.Peel.tests
Frontier.Peel.tip Frontier.Peel.tree Frontier.Peel.tree_bound
Frontier.Peel.tree_cover Frontier.Peel.trials Frontier.Peel.trials_bound
Frontier.Peel.trials_cover Frontier.Peel.trials_universal Frontier.Peel.trivial_count
Frontier.Peel.two_only Frontier.Peel.uniform Frontier.Peel.universal
Frontier.Peel.unpack Frontier.Peel.valid Frontier.Peel.weight
Frontier.Peel.weight_pos Frontier.Peel.weighted Frontier.Peel.wins
Frontier.Peel.within Frontier.Range.Batches Frontier.Range.Fresh
Frontier.Range.Refit Frontier.Range.Refit.card Frontier.Range.Refit.close
Frontier.Range.Refit.common Frontier.Range.Refit.free Frontier.Range.Refit.groups
Frontier.Range.Refit.half Frontier.Range.Refit.high Frontier.Range.Refit.inj
Frontier.Range.Refit.lengths Frontier.Range.Refit.low Frontier.Range.Refit.lower_length
Frontier.Range.Refit.margin Frontier.Range.Refit.positive Frontier.Range.Refit.privatePart
Frontier.Range.Refit.ratio Frontier.Range.Refit.recognized Frontier.Range.Refit.row_bits
Frontier.Range.Refit.short_bound Frontier.Range.Refit.split_length Frontier.Range.Refit.upper_length
Frontier.Range.Saturated Frontier.Range.bad_bundles Frontier.Range.batches
Frontier.Range.bit_product Frontier.Range.bundle Frontier.Range.ceiling
Frontier.Range.common_set Frontier.Range.cost Frontier.Range.counts
Frontier.Range.densities Frontier.Range.divisor_count Frontier.Range.ell
Frontier.Range.hear Frontier.Range.limits_ell Frontier.Range.long_level
Frontier.Range.loss Frontier.Range.many Frontier.Range.mem_counts
Frontier.Range.mem_densities Frontier.Range.mem_minimal Frontier.Range.minimal_sub
Frontier.Range.narrow Frontier.Range.optimal Frontier.Range.orbit_bound
Frontier.Range.period_bound Frontier.Range.price Frontier.Range.refit
Frontier.Range.retain Frontier.Range.rows Frontier.Range.seats
Frontier.Range.shift Frontier.Range.size_profile Frontier.Range.space
Frontier.Range.splice Frontier.Range.supply Frontier.Range.ties
Frontier.Range.ties_bound Frontier.Range.ties_lt Frontier.Range.total_loss
Frontier.Range.transfer Frontier.Range.trouble Frontier.Range.update_full
FCQuestion.adaptive_prefix FCQuestion.fixed_prefix FCQuestion.prefix_counts
FCQuestion.prefix_fits FCQuestion.prefix_key FCQuestion.prefix_labels FCQuestion.prefix_rest
FCQuestion.prefix_score FCQuestion.price_test FCQuestion.price_value
Frontier.Conflict.Better Frontier.Conflict.Circuit Frontier.Conflict.Fits
Frontier.Conflict.Hits Frontier.Conflict.PairTests Frontier.Conflict.Possible
Frontier.Conflict.Replaces Frontier.Conflict.Scores Frontier.Conflict.Tests
Frontier.Conflict.add_columns Frontier.Conflict.additional Frontier.Conflict.baseline
Frontier.Conflict.bool_all Frontier.Conflict.build Frontier.Conflict.can_avoid
Frontier.Conflict.circuit Frontier.Conflict.comes_from Frontier.Conflict.compare
Frontier.Conflict.compute Frontier.Conflict.computed Frontier.Conflict.context
Frontier.Conflict.core Frontier.Conflict.criterion Frontier.Conflict.degree
Frontier.Conflict.delete Frontier.Conflict.detected Frontier.Conflict.dual
Frontier.Conflict.equivalent Frontier.Conflict.exact Frontier.Conflict.fewer
Frontier.Conflict.fixed_iff Frontier.Conflict.free_pair Frontier.Conflict.front
Frontier.Conflict.front_iff Frontier.Conflict.frozen_loss Frontier.Conflict.full
Frontier.Conflict.hits_iff Frontier.Conflict.inside Frontier.Conflict.intersect
Frontier.Conflict.key Frontier.Conflict.key_eq Frontier.Conflict.least
Frontier.Conflict.mem_core Frontier.Conflict.mem_outcome Frontier.Conflict.mem_trim
Frontier.Conflict.minimal Frontier.Conflict.mono Frontier.Conflict.necessary
Frontier.Conflict.nested Frontier.Conflict.offset Frontier.Conflict.order
Frontier.Conflict.outcome Frontier.Conflict.pairs Frontier.Conflict.possible_iff
Frontier.Conflict.queries Frontier.Conflict.realize Frontier.Conflict.represent
Frontier.Conflict.restore Frontier.Conflict.restored Frontier.Conflict.restrict
Frontier.Conflict.restrict_prefix Frontier.Conflict.same Frontier.Conflict.scan
Frontier.Conflict.separates Frontier.Conflict.simultaneous Frontier.Conflict.small
Frontier.Conflict.split Frontier.Conflict.state Frontier.Conflict.state_iff
Frontier.Conflict.strict_example Frontier.Conflict.sufficient Frontier.Conflict.tests_iff
Frontier.Conflict.transversal Frontier.Conflict.trim Frontier.Conflict.trim_exact
Frontier.Conflict.trimmed Frontier.Conflict.two Frontier.Conflict.two_pos
Frontier.Conflict.under Frontier.Conflict.vacuum Frontier.Conflict.within
Frontier.Six.Adaptive Frontier.Six.Cover Frontier.Six.Fixed
Frontier.Six.Meets Frontier.Six.Only Frontier.Six.Pairs
Frontier.Six.Preserves Frontier.Six.Shape Frontier.Six.actual
Frontier.Six.adaptive_iff Frontier.Six.allSides Frontier.Six.attainable
Frontier.Six.balanced Frontier.Six.big Frontier.Six.blocks
Frontier.Six.cannot Frontier.Six.cap Frontier.Six.cap_le
Frontier.Six.cap_lt Frontier.Six.certificate Frontier.Six.characterize
Frontier.Six.cheap Frontier.Six.clique Frontier.Six.codes
Frontier.Six.common_bound Frontier.Six.common_labels Frontier.Six.common_price
Frontier.Six.complete_pair Frontier.Six.cost Frontier.Six.cross
Frontier.Six.crossing Frontier.Six.decoded Frontier.Six.disjoint_iff
Frontier.Six.distinct Frontier.Six.divides Frontier.Six.divisor
Frontier.Six.essential Frontier.Six.evenRows Frontier.Six.exponential
Frontier.Six.family Frontier.Six.fits Frontier.Six.fixed_iff
Frontier.Six.fixed_minimum Frontier.Six.forced Frontier.Six.forced_cost
Frontier.Six.halves Frontier.Six.hits Frontier.Six.hits_all
Frontier.Six.identify Frontier.Six.identify_mem Frontier.Six.implements
Frontier.Six.in_state Frontier.Six.incidences Frontier.Six.inevitable
Frontier.Six.inevitable_iff Frontier.Six.kept Frontier.Six.label
Frontier.Six.label_eq Frontier.Six.label_fits Frontier.Six.label_lt
Frontier.Six.lone Frontier.Six.lower Frontier.Six.lower_key
Frontier.Six.major Frontier.Six.meeting Frontier.Six.minor
Frontier.Six.move Frontier.Six.need_six Frontier.Six.nested
Frontier.Six.number Frontier.Six.number_inj Frontier.Six.number_lt
Frontier.Six.one Frontier.Six.overlap Frontier.Six.pad
Frontier.Six.paid Frontier.Six.pair Frontier.Six.pairs
Frontier.Six.part Frontier.Six.peak Frontier.Six.peak_exists
Frontier.Six.place Frontier.Six.place_inj Frontier.Six.place_lt
Frontier.Six.point Frontier.Six.point_two Frontier.Six.point_union
Frontier.Six.preserves Frontier.Six.quantifiers Frontier.Six.rectangle
Frontier.Six.rectangle_bound Frontier.Six.rectangles Frontier.Six.reduced
Frontier.Six.remove Frontier.Six.replacement Frontier.Six.residue
Frontier.Six.same_side Frontier.Six.same_union Frontier.Six.side
Frontier.Six.side_major Frontier.Six.six Frontier.Six.small_cover
Frontier.Six.through Frontier.Six.total Frontier.Six.two_blocks
Frontier.Six.unavoidable Frontier.Six.unique Frontier.Six.unique_side
Frontier.Six.upper Frontier.Six.upper_key
Erdos278.bag_agrees Erdos278.bag_bound Erdos278.bag_maximum
Erdos278.bag_plan Erdos278.bag_ready Erdos278.bag_residues
Erdos278.bag_value Erdos278.bag_witness FCQuestion.bag_bound
FCQuestion.bag_lift FCQuestion.bag_match FCQuestion.bag_maximum
FCQuestion.bag_net FCQuestion.bag_places FCQuestion.bag_plan
FCQuestion.bag_residues FCQuestion.bag_safe FCQuestion.bag_value
FCQuestion.bag_width FCQuestion.cut_edges FCQuestion.cut_length
FCQuestion.cut_score FCQuestion.cut_size FCQuestion.path_exact
FCQuestion.path_key FCQuestion.path_response FCQuestion.path_test
Frontier.Bags.Best Frontier.Bags.Book Frontier.Bags.Built
Frontier.Bags.Clear Frontier.Bags.Cycle.boundary Frontier.Bags.Cycle.clear_left
Frontier.Bags.Cycle.clear_right Frontier.Bags.Cycle.compared Frontier.Bags.Cycle.different
Frontier.Bags.Cycle.distinct Frontier.Bags.Cycle.inevitable_pair Frontier.Bags.Cycle.long
Frontier.Bags.Cycle.n Frontier.Bags.Cycle.positive Frontier.Bags.Cycle.same
Frontier.Bags.Cycle.short Frontier.Bags.Cycle.x Frontier.Bags.Cycle.y
Frontier.Bags.Dominates Frontier.Bags.Equal Frontier.Bags.Equal.of_eq
Frontier.Bags.Equal.refl Frontier.Bags.Equal.restrict Frontier.Bags.Equal.symm
Frontier.Bags.Equal.trans Frontier.Bags.Fits Frontier.Bags.Fits.restrict
Frontier.Bags.Graft Frontier.Bags.Graft.flip Frontier.Bags.Item
Frontier.Bags.Notes Frontier.Bags.Read Frontier.Bags.Ready
Frontier.Bags.Small Frontier.Bags.Sound Frontier.Bags.Tree
Frontier.Bags.Valid Frontier.Bags.above Frontier.Bags.absorb
Frontier.Bags.agree Frontier.Bags.all4 Frontier.Bags.all_later
Frontier.Bags.all_powers Frontier.Bags.ancestor Frontier.Bags.arcs
Frontier.Bags.ask Frontier.Bags.attained Frontier.Bags.available
Frontier.Bags.back Frontier.Bags.bag Frontier.Bags.bag_sub
Frontier.Bags.base Frontier.Bags.best Frontier.Bags.bottom_up
Frontier.Bags.bound Frontier.Bags.bound_clear Frontier.Bags.budget
Frontier.Bags.build Frontier.Bags.built Frontier.Bags.captured
Frontier.Bags.change Frontier.Bags.charges Frontier.Bags.child
Frontier.Bags.chosen Frontier.Bags.collected Frontier.Bags.combine
Frontier.Bags.common_bag Frontier.Bags.complete Frontier.Bags.contains
Frontier.Bags.containsSet Frontier.Bags.cost_join Frontier.Bags.covered
Frontier.Bags.decode Frontier.Bags.decoded Frontier.Bags.density
Frontier.Bags.descend Frontier.Bags.detects Frontier.Bags.digit
Frontier.Bags.dim Frontier.Bags.direct Frontier.Bags.divisors
Frontier.Bags.encoded Frontier.Bags.enough Frontier.Bags.entries
Frontier.Bags.exact_length Frontier.Bags.factor Frontier.Bags.faithful
Frontier.Bags.false_subtraction Frontier.Bags.few Frontier.Bags.fill
Frontier.Bags.first Frontier.Bags.first_le Frontier.Bags.first_three
Frontier.Bags.flipped Frontier.Bags.generate Frontier.Bags.greatest
Frontier.Bags.grid Frontier.Bags.group Frontier.Bags.hits4
Frontier.Bags.in_root Frontier.Bags.in_scope Frontier.Bags.incoming
Frontier.Bags.incompatible Frontier.Bags.induced Frontier.Bags.injective
Frontier.Bags.input_bound Frontier.Bags.inside Frontier.Bags.internal
Frontier.Bags.joined Frontier.Bags.labels Frontier.Bags.left
Frontier.Bags.left3 Frontier.Bags.letter Frontier.Bags.linear
Frontier.Bags.linear_table Frontier.Bags.links Frontier.Bags.links_sub
Frontier.Bags.literal Frontier.Bags.lives Frontier.Bags.localWord
Frontier.Bags.locals Frontier.Bags.maps Frontier.Bags.maps_letter
Frontier.Bags.matchOn Frontier.Bags.match_iff Frontier.Bags.maximal
Frontier.Bags.merge Frontier.Bags.merged Frontier.Bags.moving
Frontier.Bags.no_loss Frontier.Bags.nodes Frontier.Bags.notesAt
Frontier.Bags.on_subset Frontier.Bags.ordered Frontier.Bags.outgoing
Frontier.Bags.output Frontier.Bags.owned Frontier.Bags.owner
Frontier.Bags.pair_cell Frontier.Bags.permute Frontier.Bags.places
Frontier.Bags.plan Frontier.Bags.plant Frontier.Bags.planted
Frontier.Bags.power Frontier.Bags.proj Frontier.Bags.query
Frontier.Bags.readAt Frontier.Bags.reads Frontier.Bags.ready
Frontier.Bags.recode Frontier.Bags.record Frontier.Bags.rename
Frontier.Bags.repaint Frontier.Bags.repainted Frontier.Bags.reword
Frontier.Bags.right Frontier.Bags.right3 Frontier.Bags.row
Frontier.Bags.rows Frontier.Bags.same_cost Frontier.Bags.same_group
Frontier.Bags.same_letter Frontier.Bags.scope Frontier.Bags.separates
Frontier.Bags.shared2 Frontier.Bags.short Frontier.Bags.size
Frontier.Bags.size_bag Frontier.Bags.sized Frontier.Bags.sound
Frontier.Bags.sparse Frontier.Bags.successive Frontier.Bags.symbol
Frontier.Bags.takeAt Frontier.Bags.terms Frontier.Bags.translated
Frontier.Bags.triangle Frontier.Bags.value Frontier.Bags.volume
Frontier.Bags.width Frontier.Bags.wins Frontier.Bags.within
Frontier.Bags.witness Frontier.Bags.word Frontier.Bags.word_lt
Frontier.Bags.work Frontier.Bags.write Frontier.Cuts.CoveredAt
Frontier.Cuts.Dense Frontier.Cuts.Model Frontier.Cuts.Model.answer
Frontier.Cuts.Model.bijective Frontier.Cuts.Model.bounds Frontier.Cuts.Model.counts
Frontier.Cuts.Model.discard Frontier.Cuts.Model.divisor Frontier.Cuts.Model.domain
Frontier.Cuts.Model.down Frontier.Cuts.Model.improve Frontier.Cuts.Model.input_pos
Frontier.Cuts.Model.keep Frontier.Cuts.Model.live Frontier.Cuts.Model.pair
Frontier.Cuts.Model.pair_sum Frontier.Cuts.Model.pos Frontier.Cuts.Model.precision
Frontier.Cuts.Model.pull Frontier.Cuts.Model.reindex Frontier.Cuts.Model.round
Frontier.Cuts.Model.solo_sum Frontier.Cuts.Model.solve Frontier.Cuts.Model.third
Frontier.Cuts.Model.triple_span Frontier.Cuts.Model.up Frontier.Cuts.across
Frontier.Cuts.adjacent Frontier.Cuts.at_point Frontier.Cuts.avoid
Frontier.Cuts.big Frontier.Cuts.close Frontier.Cuts.collective
Frontier.Cuts.colour Frontier.Cuts.construct Frontier.Cuts.core
Frontier.Cuts.crowd Frontier.Cuts.decode Frontier.Cuts.digits
Frontier.Cuts.disjoint Frontier.Cuts.distinct Frontier.Cuts.edges
Frontier.Cuts.encode Frontier.Cuts.every Frontier.Cuts.factors
Frontier.Cuts.far Frontier.Cuts.floorSize Frontier.Cuts.floor_bounds
Frontier.Cuts.gap Frontier.Cuts.gcd_shift Frontier.Cuts.initial
Frontier.Cuts.input Frontier.Cuts.joint Frontier.Cuts.length
Frontier.Cuts.lengthBound Frontier.Cuts.local_counts Frontier.Cuts.mass
Frontier.Cuts.mass_eq Frontier.Cuts.maximum Frontier.Cuts.mem_edges
Frontier.Cuts.mem_pending Frontier.Cuts.mem_rows Frontier.Cuts.move
Frontier.Cuts.multiplier Frontier.Cuts.offset Frontier.Cuts.paint
Frontier.Cuts.pending Frontier.Cuts.positive Frontier.Cuts.raw
Frontier.Cuts.realizes Frontier.Cuts.reduction Frontier.Cuts.rest
Frontier.Cuts.retained Frontier.Cuts.row Frontier.Cuts.rows
Frontier.Cuts.score Frontier.Cuts.seed Frontier.Cuts.share
Frontier.Cuts.shift Frontier.Cuts.side Frontier.Cuts.single_sum
Frontier.Cuts.size Frontier.Cuts.solo Frontier.Cuts.split
Frontier.Cuts.survives Frontier.Cuts.uncut Frontier.Cuts.uncut_le
Frontier.Cuts.union_sum Frontier.Paths.Admissible Frontier.Paths.Arc
Frontier.Paths.Arc.forced Frontier.Paths.Arc.link Frontier.Paths.Arc.probe
Frontier.Paths.Arc.symm Frontier.Paths.Below Frontier.Paths.Box
Frontier.Paths.Coherent Frontier.Paths.Coherent.finish Frontier.Paths.Coherent.insert
Frontier.Paths.Coherent.pin Frontier.Paths.Covers Frontier.Paths.Example.a
Frontier.Paths.Example.b Frontier.Paths.Example.c Frontier.Paths.Example.clear
Frontier.Paths.Example.detour Frontier.Paths.Example.direction Frontier.Paths.Example.fork
Frontier.Paths.Example.monotone Frontier.Paths.Example.pins Frontier.Paths.Example.rowSizes
Frontier.Paths.Example.strict Frontier.Paths.Example.switched Frontier.Paths.Example.tailEdges
Frontier.Paths.Example.three Frontier.Paths.Example.two Frontier.Paths.Exposes
Frontier.Paths.Fewer Frontier.Paths.Fixed Frontier.Paths.Fixed.pin
Frontier.Paths.Higher Frontier.Paths.Link Frontier.Paths.Link.divides
Frontier.Paths.Link.enlarge Frontier.Paths.Link.lower Frontier.Paths.Link.reverse
Frontier.Paths.Link.through Frontier.Paths.Lower Frontier.Paths.More
Frontier.Paths.Pass Frontier.Paths.Pinned Frontier.Paths.Pinned.graph_eq
Frontier.Paths.Positive Frontier.Paths.Positive.demand Frontier.Paths.Positive.symm
Frontier.Paths.Rule Frontier.Paths.Segment Frontier.Paths.Segment.divides
Frontier.Paths.Segment.ends Frontier.Paths.Segment.ends_dvd Frontier.Paths.Segment.forced
Frontier.Paths.Segment.probe Frontier.Paths.Segment.suffix Frontier.Paths.Segment.weaken
Frontier.Paths.Test Frontier.Paths.Test.congr Frontier.Paths.Test.counts
Frontier.Paths.Test.multiplicities Frontier.Paths.Test.relabel Frontier.Paths.Test.swap
Frontier.Paths.Test.symm Frontier.Paths.acts Frontier.Paths.add_meetings
Frontier.Paths.admissible_key Frontier.Paths.admissible_row Frontier.Paths.answer
Frontier.Paths.balance Frontier.Paths.byKey Frontier.Paths.byRow
Frontier.Paths.card_pos_eq Frontier.Paths.carry Frontier.Paths.clip
Frontier.Paths.clip_mod Frontier.Paths.coarsest Frontier.Paths.comparisons
Frontier.Paths.constrained Frontier.Paths.controls Frontier.Paths.covered
Frontier.Paths.criterion Frontier.Paths.direct Frontier.Paths.distribution
Frontier.Paths.divide Frontier.Paths.divisor Frontier.Paths.equal_below
Frontier.Paths.equal_key Frontier.Paths.exact Frontier.Paths.exact_count
Frontier.Paths.feasible Frontier.Paths.good Frontier.Paths.higher
Frontier.Paths.included Frontier.Paths.injective Frontier.Paths.interchangeable
Frontier.Paths.key Frontier.Paths.key_dvd Frontier.Paths.least
Frontier.Paths.live Frontier.Paths.lookup Frontier.Paths.lookup_eq
Frontier.Paths.lower Frontier.Paths.lower_exact Frontier.Paths.mask_equal
Frontier.Paths.mem_direct Frontier.Paths.mem_positive Frontier.Paths.mem_responses
Frontier.Paths.mem_solutions Frontier.Paths.mem_tests Frontier.Paths.multiplicity
Frontier.Paths.order Frontier.Paths.pairSum Frontier.Paths.pair_le
Frontier.Paths.penalize Frontier.Paths.periodAt Frontier.Paths.possible
Frontier.Paths.prepend Frontier.Paths.price Frontier.Paths.price_eq
Frontier.Paths.price_le Frontier.Paths.projection Frontier.Paths.read
Frontier.Paths.realize Frontier.Paths.relevant Frontier.Paths.reset
Frontier.Paths.reset_fixed Frontier.Paths.responses Frontier.Paths.reward
Frontier.Paths.rounds Frontier.Paths.schedule Frontier.Paths.seen
Frontier.Paths.shrunk Frontier.Paths.solutions Frontier.Paths.subset_pay
Frontier.Paths.table Frontier.Paths.table_eq Frontier.Paths.test_positive
Frontier.Paths.tests Frontier.Paths.translate Frontier.Paths.upper_order
Frontier.Paths.val Frontier.Paths.volume Frontier.Paths.volume_eq
Frontier.Sieve.Ended Frontier.Sieve.Stable Frontier.Sieve.Thin
Frontier.Sieve.after Frontier.Sieve.alphabet Frontier.Sieve.at_row
Frontier.Sieve.bits Frontier.Sieve.blocked Frontier.Sieve.bounded
Frontier.Sieve.ceiling Frontier.Sieve.cells Frontier.Sieve.common
Frontier.Sieve.contains_core Frontier.Sieve.counted Frontier.Sieve.decay
Frontier.Sieve.density Frontier.Sieve.depthBound Frontier.Sieve.descending
Frontier.Sieve.divides_stride Frontier.Sieve.done Frontier.Sieve.edge
Frontier.Sieve.edge_pos Frontier.Sieve.erase Frontier.Sieve.exact_lift
Frontier.Sieve.excess Frontier.Sieve.exists_move Frontier.Sieve.final_state
Frontier.Sieve.finished Frontier.Sieve.firstMove Frontier.Sieve.first_mem
Frontier.Sieve.fits Frontier.Sieve.fresh Frontier.Sieve.half
Frontier.Sieve.height_le Frontier.Sieve.high Frontier.Sieve.high_eq
Frontier.Sieve.holds Frontier.Sieve.improves Frontier.Sieve.included
Frontier.Sieve.keep Frontier.Sieve.keep_symm Frontier.Sieve.level
Frontier.Sieve.level_count Frontier.Sieve.lift Frontier.Sieve.limited
Frontier.Sieve.loose Frontier.Sieve.low Frontier.Sieve.many
Frontier.Sieve.mem_cells Frontier.Sieve.mem_erase Frontier.Sieve.mem_high
Frontier.Sieve.mem_loose Frontier.Sieve.mono Frontier.Sieve.moves
Frontier.Sieve.neighbors Frontier.Sieve.net Frontier.Sieve.other
Frontier.Sieve.part Frontier.Sieve.pos Frontier.Sieve.present
Frontier.Sieve.preserved Frontier.Sieve.price Frontier.Sieve.prime_le
Frontier.Sieve.proper Frontier.Sieve.repair Frontier.Sieve.result
Frontier.Sieve.run Frontier.Sieve.safe Frontier.Sieve.select
Frontier.Sieve.shrink Frontier.Sieve.simple_erase Frontier.Sieve.small
Frontier.Sieve.small_lift Frontier.Sieve.stable Frontier.Sieve.step
Frontier.Sieve.stride Frontier.Sieve.stuck Frontier.Sieve.sumOn
Frontier.Sieve.swap Frontier.Sieve.trial Frontier.Sieve.turn
Frontier.Sieve.turn_avoids Frontier.Sieve.upper Frontier.Sieve.user
Frontier.Sieve.users
""".split())
LEGACY = {"Erdos278.agrees_with_cb4b2f8","Erdos278.period_spectrum","Erdos278.erdos_278_max",
          "Erdos278.aligned_le","Erdos278.answer"}
def check(ok, error):
    if not ok:
        raise ValueError(error)
def sha(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for chunk in iter(lambda: f.read(2**20), b''):
            h.update(chunk)
    return h.hexdigest()
def same(actual,expected,what):
    a,e = list(actual),list(expected)
    check(a and len(a)==len(set(a)) and Counter(a)==Counter(e),
          f"{what}: received {len(a)}, expected {len(e)}, missing {sorted(set(e)-set(a))[:6]}, extra {sorted(set(a)-set(e))[:6]}")
def uncomment(text):
    # No string literals are needed in the mathematical sources.
    i,level,out = 0,0,[]
    while i < len(text):
        t = text[i:i+2]
        if level == 0 and t == '--':
            i = text.find('\n',i)
            if i<0: break
            continue
        if t == '/-':
            level += 1
            out.append(' ')
            i += 2
        elif level and t == '-/':
            level -= 1
            i += 2
        else:
            if not level or text[i]=='\n':
                out.append(text[i])
            i += 1
    check(level==0,"unterminated comment")
    return ''.join(out)

def module(p):
    return '.'.join(p.with_suffix('').parts)
def rel(mod):
    return Path(*mod.split('.')).with_suffix('.lean')

def sources(root,old=False):
    if old:
        fs = [Path('Erdos278.lean'),*(p.relative_to(root) for p in (root/'Erdos278').rglob('*.lean'))]
        files = {module(f):root/f for f in fs}
        files['Legacy'] = root/'Legacy.lean' if (root/'Legacy.lean').exists() else BASE/'checks/Legacy.lean'
        return files
    paths = [root/'Frontier.lean', root/'Interface.lean', *(root/'Frontier').rglob('*.lean')]
    return {module(p.relative_to(root)):p for p in paths}

def listing(files):
    roots = []
    mods = []
    for m,p in sorted(files.items()):
        code = uncomment(p.read_text())
        ban = r'\b(sorry|sorryAx|admit|axiom|unsafe|(?<!\.)partial|native_decide|run_cmd|elab|macro|implemented_by|extern|set_option|opaque|nonrec|as_aux_lemma|ofReduceBool|ofReduceNat|reduceBool|reduceNat)\b|#(eval|reduce|check)'
        bad = re.search(ban,code)
        check(not bad, f'forbidden source token {m}: {bad and bad[0]}')
        mods.append(f'{m}\t{sha(p)}')
        stack = []
        for i,line in enumerate(code.splitlines(),1):
            line = line.rstrip()
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line == "noncomputable section":
                stack.append("")
            elif line=="end" or line.startswith("end "):
                check(stack and stack.pop() == line[3:].strip(),f'namespace mismatch {m}:{i}')
            match = re.match(r'^(?:@\[simp\] )?(?:noncomputable )?(theorem|abbrev|structure|def|inductive|instance)\s+(\S+)',line)
            if match:
                k,n = match.groups()
                if k=="instance":
                    check(n=="alphabetNonempty" and ": Nonempty " in line,"unknown instance kind")
                k = {"theorem":"thm","instance":"thm","structure":"ind","inductive":"ind"}.get(k,"def")
                name = '.'.join([s for s in stack if s]+[n])
                roots.append(f'{name}\t{k}\t{m}\t{i}')
            else:
                check(not re.match(r'^\s*(?:@[\S]+\s+|noncomputable\s+|private\s+)*(theorem|abbrev|def|structure|inductive|lemma|instance)\s+',line),f'unscanned declaration {m}:{i}')
        check(not any(stack),f'unclosed namespace {m}')
    names = [r.split('\t',1)[0] for r in roots]
    same(names, names, 'unique declarations')
    return mods,roots

def read(column):
    return (BASE/'checks'/column).read_text().splitlines()

def expected(old=False):
    mods,roots = {},{}
    for prefix in (['main','legacy'] if old else ['main']):
        for row in read(prefix+'.modules'):
            m,d = row.split('\t')
            check(m not in mods,"repeated module")
            mods[m] = d
        for row in read(prefix+'.roots'):
            n,k,m,l = row.split('\t')
            check(n not in roots and m in mods,"invalid root")
            roots[n] = (k,m,int(l))
    req = DECISIVE | (LEGACY if old else set())
    check(not (req-roots.keys()),f"missing required declarations {sorted(req-roots.keys())}")
    return mods,roots

def validate(root,old):
    mods,roots = expected(old)
    for o in ([False,True] if old else [False]):
        label = 'legacy' if o else 'main'
        mm,rr = listing(sources(root,o))
        same(mm,read(label+'.modules'),label+' source set and SHA-256')
        same(rr,read(label+'.roots'),label+' root declarations')
    check((root/'Interface.lean').read_text()==bridge.generate(),"the isolated FC adapter has changed")
    edges = {}
    for m in mods:
        deps = re.findall(r'^import (\S+)',uncomment((root/rel(m)).read_text()),re.M)
        local = [x for x in deps if not x.startswith("Mathlib.")]
        check(all(x in mods for x in local),f'unknown import in {m}')
        if m.startswith('Frontier'):
            check(all(x.startswith("Frontier.") for x in local),f'unexpected project import in {m}')
        edges[m] = set(local)
    reach = set()
    todo = ['Frontier','Interface'] + (['Legacy'] if old else [])
    while todo:
        n = todo.pop()
        if n not in reach:
            reach.add(n)
            todo.extend(edges[n])
    same(reach,mods,'modules reachable from build targets')
    return mods,roots
