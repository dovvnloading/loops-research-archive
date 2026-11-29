import Std

/-!
# Source-ledger dependency and conditional-hypothesis audit

Generated from the canonical `ledger.json` source lock.
Run `python code/verify_lean_frontier_sync.py` after any ledger edit.

This encodes the status *reported by the research ledger*, NOT a proof of
the 479 mathematical statements. In particular, `.ledgerProved` is a
documentary status and may carry open hypothesis references. Hypotheses
are kept distinct from ordinary dependencies to prevent promotion of a
conditional theorem to an unconditional one.

Nodes are ordered topologically across BOTH dependencies and explicit
hypotheses. Backward-only edges provide a kernel-checked acyclicity
certificate for the mirrored source graph.
-/

namespace LoopsFormal.ResearchLedger

inductive Status where
  | sourceImported
  | ledgerProved
  | openGoal
  deriving BEq, DecidableEq, Inhabited, Repr

structure Claim where
  id : String
  status : Status
  deps : List Nat
  assumptions : List Nat
  deriving Inhabited, Repr

/-- Canonical 2026-07-27 ledger statuses, dependency edges, and
    separately recorded conditional hypothesis edges. -/
def claims : Array Claim := #[
  ⟨"YOCCOZ", .sourceImported, [], []⟩,
  ⟨"BLOT_ROOT", .sourceImported, [], []⟩,
  ⟨"BLOT_NONPARABOLIC_LIMIT_MODULUS_COLLAPSE", .sourceImported, [], []⟩,
  ⟨"FATOU_PARABOLIC_BASIN_CRITICAL_CYCLE", .sourceImported, [], []⟩,
  ⟨"CHERAGHI_SHISHIKURA_QG_MLC", .sourceImported, [], []⟩,
  ⟨"LEVIN_EXPONENTIAL_RENORMALIZATION_MLC", .sourceImported, [], []⟩,
  ⟨"LEVIN_FAST_SMALL_ROTATION_MLC", .sourceImported, [], []⟩,
  ⟨"LEVIN_THEOREM7_SATELLITE_MLC", .sourceImported, [], []⟩,
  ⟨"ELEPHANT_EYES_APRIORI_BOUNDS", .sourceImported, [], []⟩,
  ⟨"KKL_TRANSLATION", .sourceImported, [], []⟩,
  ⟨"KKL_THICK_THIN", .sourceImported, [], []⟩,
  ⟨"KKL_WAD_SUPPORT", .sourceImported, [], []⟩,
  ⟨"KKL_VALUE_CONTRACTION", .sourceImported, [], []⟩,
  ⟨"KKL_OCCUPANCY_TRICHOTOMY", .sourceImported, [], []⟩,
  ⟨"KKL_PARABOLIC_TAME_AMPLIFICATION", .sourceImported, [], []⟩,
  ⟨"KKL_IDEAL_PULLBACK_NATIVE", .sourceImported, [], []⟩,
  ⟨"ALEXANDER_DUALITY_COMPACTA", .sourceImported, [], []⟩,
  ⟨"DL_TRANSITIONAL_PERIPHERAL", .sourceImported, [], []⟩,
  ⟨"DL_TILE_SCALING", .sourceImported, [], []⟩,
  ⟨"LYUBICH_PRINCIPAL_RETURN_MAP", .sourceImported, [], []⟩,
  ⟨"KL_DECORATION_ESCAPE_PUZZLE", .sourceImported, [], []⟩,
  ⟨"KKL_NATIVE_TERMINAL_HUBBARD_TREE", .sourceImported, [], []⟩,
  ⟨"PERIODICALLY_REPELLING_FILLED_JULIA_EMPTY_INTERIOR", .sourceImported, [], []⟩,
  ⟨"PQL_SAME_FILLED_CONTINUUM_QUADRATIC_LIKE_RESTRICTION", .sourceImported, [], []⟩,
  ⟨"DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING", .sourceImported, [], []⟩,
  ⟨"KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY", .sourceImported, [], []⟩,
  ⟨"DOUADY_HUBBARD_QL_EXTERNAL_PRIME_END_EXACTNESS", .sourceImported, [], []⟩,
  ⟨"KKL_FIXED_END_IMMERSION_DECOMPOSITION", .sourceImported, [], []⟩,
  ⟨"KL06_EXTREMAL_WIDTH_SERIES_HOLOMORPHIC_RULES", .sourceImported, [], []⟩,
  ⟨"DL23_ANNULAR_WAVE_BUFFER_EXTRACTION", .sourceImported, [], []⟩,
  ⟨"KKL_LAMINATION_PUSHFORWARD_DEGREE_BOUND", .sourceImported, [], []⟩,
  ⟨"KKL_WAVE_PUSHFORWARD_STATED", .sourceImported, [], []⟩,
  ⟨"DL_NATIVE_RECTIFIABLE_RELATIVE_DISCARD_BOUND", .sourceImported, [], []⟩,
  ⟨"KKL_PRIMITIVE_ROTATION_LIMB_CYCLE_DATA", .sourceImported, [], []⟩,
  ⟨"KKL_TYPED_VALUE_INCIDENCE", .ledgerProved, [], []⟩,
  ⟨"KKL_PRINTED_CLONE_EQUATION_NO_GO", .ledgerProved, [], []⟩,
  ⟨"KKL_CLONE_EIGEN", .ledgerProved, [], []⟩,
  ⟨"REGIME_PARTITION", .ledgerProved, [], []⟩,
  ⟨"UNMARKED_NO_GO", .ledgerProved, [1], []⟩,
  ⟨"BACKWARD_RECORD", .ledgerProved, [], []⟩,
  ⟨"MARKING_QUOTIENT_NO_GO", .ledgerProved, [], []⟩,
  ⟨"TRANSLATION_ORBIT_TYPES", .ledgerProved, [], []⟩,
  ⟨"RELATIVE_TAIL_CONTROL", .ledgerProved, [9], []⟩,
  ⟨"CONE_REDUCTION", .ledgerProved, [], []⟩,
  ⟨"HOMOGENEOUS_LYAPUNOV_REDUCTION", .ledgerProved, [], []⟩,
  ⟨"ERROR_STABLE_LYAPUNOV_REDUCTION", .ledgerProved, [], []⟩,
  ⟨"FORWARD_CONTRACTION_REDUCTION", .ledgerProved, [], []⟩,
  ⟨"GROUPED_BLOCK_CONTRACTION_REDUCTION", .ledgerProved, [46], []⟩,
  ⟨"PRIME_END_RETURN", .ledgerProved, [], []⟩,
  ⟨"CRITICAL_VALUE_PULLBACK", .ledgerProved, [], []⟩,
  ⟨"FULLIFICATION", .ledgerProved, [], []⟩,
  ⟨"GLOBAL_DEGREE_NO_GO", .ledgerProved, [48, 49], []⟩,
  ⟨"DEGREE_TWO_FACTORIZATION", .ledgerProved, [], []⟩,
  ⟨"QUADRATIC_PULLBACK_DICHOTOMY", .ledgerProved, [49], []⟩,
  ⟨"STAGEWISE_FACTORIZATION", .ledgerProved, [53, 52], []⟩,
  ⟨"QL_RETURN_FACTORIZATION", .ledgerProved, [52], []⟩,
  ⟨"FINITE_HORIZON_TRUNCATION", .ledgerProved, [], []⟩,
  ⟨"STAGE_FORWARD_CLOSURE", .ledgerProved, [], []⟩,
  ⟨"RELATIVE_COVER_LIFT", .ledgerProved, [], []⟩,
  ⟨"TOPOLOGY_WIDTH_NO_GO", .ledgerProved, [], []⟩,
  ⟨"INFLATION_MODULUS_MONOTONICITY", .ledgerProved, [], []⟩,
  ⟨"FINITE_LOCAL_SATURATION", .ledgerProved, [53, 52], []⟩,
  ⟨"CONNECTED_EXTERIOR_CALIBRATION", .ledgerProved, [60], []⟩,
  ⟨"WAD_CORRIDOR_SANDWICH", .ledgerProved, [9, 10], []⟩,
  ⟨"COMPLEXITY_COORDINATE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"HARMONIC_LINEAR_NO_GO", .ledgerProved, [], []⟩,
  ⟨"BOUNDED_FANOUT_BOTTLENECK", .ledgerProved, [], []⟩,
  ⟨"ORBIT_PACKING", .ledgerProved, [11], []⟩,
  ⟨"TRANSLATION_DENSITY_IDENTITY", .ledgerProved, [9], []⟩,
  ⟨"SQRT_ERROR_ABSORPTION", .ledgerProved, [], []⟩,
  ⟨"CONDITIONAL_NEUTRAL_CORRIDOR_ABSORPTION", .ledgerProved, [18, 69], []⟩,
  ⟨"COMMON_WIDTH_BRIDGE", .ledgerProved, [], []⟩,
  ⟨"REPLICATION_AMORTIZATION", .ledgerProved, [63], []⟩,
  ⟨"CONGESTION_AMORTIZATION", .ledgerProved, [63], []⟩,
  ⟨"TREE_NERVE_FULLNESS", .ledgerProved, [], []⟩,
  ⟨"TREE_HULL_COMPLEXITY", .ledgerProved, [74], []⟩,
  ⟨"VIRTUAL_LIMB_TREE_BOUND", .ledgerProved, [], []⟩,
  ⟨"VIRTUAL_BRANCH_QUANTIFIER_ASSEMBLY", .ledgerProved, [], []⟩,
  ⟨"ABSTRACT_SECTION4_STATIC_TRICHOTOMY", .ledgerProved, [76], []⟩,
  ⟨"LOCALIZED_CRITICAL_ENCOUNTER_DEGREE", .ledgerProved, [52], []⟩,
  ⟨"LINEAR_MARKING_DENSITY_ABSORPTION", .ledgerProved, [], []⟩,
  ⟨"TAME_VALUE_OBSTRUCTION", .ledgerProved, [], []⟩,
  ⟨"CONDITIONAL_VIRTUAL_TAME_TRANSFER", .ledgerProved, [14, 12, 79, 80, 81], []⟩,
  ⟨"ROTATION_RELABEL_NO_GO", .ledgerProved, [], []⟩,
  ⟨"KKL_WAVE_ATOMIC_SOURCE_OCCURRENCE_MANIFEST", .ledgerProved, [], []⟩,
  ⟨"KKL_BOUNDED_VISITS_INTERVAL_GROWTH_REPAIR", .openGoal, [84], []⟩,
  ⟨"FINITE_HORIZON_WAVE_BOUND", .ledgerProved, [], [85]⟩,
  ⟨"DEGREE_TWO_FAST_FORWARD_NO_GO", .ledgerProved, [], []⟩,
  ⟨"N1_PREPRUNING_BOREL_WAVE_ATLAS", .ledgerProved, [], []⟩,
  ⟨"N1_BOREL_RECTIFIABLE_CORE_REDUCTION", .ledgerProved, [88], []⟩,
  ⟨"DL_RELATIVE_DISCARD_FAMILY_BOUND", .ledgerProved, [89, 32], []⟩,
  ⟨"BOREL_WIDTH_ENVELOPE_PRUNING", .ledgerProved, [], []⟩,
  ⟨"KKL_STATIONARY_ONE_RETAINED_CHAIN", .ledgerProved, [], []⟩,
  ⟨"STANDARD_BOREL_ORDERED_WAVE_REALIZATION", .ledgerProved, [88, 90, 91, 92], []⟩,
  ⟨"KKL_STATIONARY_RELATIVE_WAVE_CONTINUATION_ANALYTIC", .ledgerProved, [90, 91, 93, 92], []⟩,
  ⟨"KKL_STATIONARY_RELATIVE_WAVE_CONTINUATION", .ledgerProved, [94], []⟩,
  ⟨"KKL_STATIONARY_MAXIMAL_ONE_SIDED_WINDOW_REDUCTION", .ledgerProved, [], []⟩,
  ⟨"KKL_STATIONARY_CRITICAL_LIMB_INVERSE_BRANCH", .ledgerProved, [33], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_SMALL_JULIA_PREDECESSOR_CHAIN", .ledgerProved, [21, 33, 97], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN", .ledgerProved, [21, 97, 98], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT", .openGoal, [99, 98], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_DEPTH_H", .openGoal, [99, 98], []⟩,
  ⟨"FINITE_MARKED_TREE_TERMINAL_PRUNING", .ledgerProved, [], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_ALPHA_PREDECESSOR_CHAIN", .ledgerProved, [97], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_ENDPOINT_CYCLE_AVOIDANCE", .ledgerProved, [33, 103], []⟩,
  ⟨"KKL_STATIONARY_TERMINAL_CRITICAL_LIMB_INVERSE_SHEETS", .ledgerProved, [33, 97, 103], []⟩,
  ⟨"PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR", .ledgerProved, [22, 23], []⟩,
  ⟨"KKL_STATIONARY_LC_TERMINAL_SHEET_MCI", .ledgerProved, [102, 21, 99, 104, 105, 106], []⟩,
  ⟨"KKL_STATIONARY_MODEL_TERMINAL_SHEET_INCIDENCE", .ledgerProved, [102, 21, 105], []⟩,
  ⟨"KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT", .openGoal, [21, 108, 99], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE", .openGoal, [99, 21, 107, 108, 109], []⟩,
  ⟨"KKL_STATIONARY_CRITICAL_LIMB_ORBIT_DISTINCTNESS", .ledgerProved, [21, 33], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_PREDECESSOR_CONTINUUM_SATURATION", .ledgerProved, [21, 33, 99], []⟩,
  ⟨"KKL_STATIONARY_LINE1598_TREE_DISJOINTNESS_REDUCTION", .ledgerProved, [111, 112, 99], [110]⟩,
  ⟨"KKL_STATIONARY_INCOMING_WINDOW_ANCHOR", .openGoal, [96, 99, 100, 101, 110, 113], []⟩,
  ⟨"PQL_STRICT_SYNCHRONIZED_CHAIN_RECONSTRUCTION", .ledgerProved, [], []⟩,
  ⟨"PQL_SEGMENTED_OCCURRENCE_RECONSTRUCTION", .ledgerProved, [115], []⟩,
  ⟨"PQL_ITERATE_FILLED_GRAPH_NATURALITY", .ledgerProved, [23], []⟩,
  ⟨"KKL_STATIONARY_FINITE_EMBEDDED_COLLAR_NATURALITY", .ledgerProved, [117], []⟩,
  ⟨"KKL_STATIONARY_TWO_OCCURRENCE_BINDER", .openGoal, [114, 92, 116, 118], []⟩,
  ⟨"KKL_STATIONARY_RETAINED_PORTION_REALIZATION", .openGoal, [119], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_SEPARATOR_REALIZATION", .openGoal, [21, 98, 103, 105], []⟩,
  ⟨"KKL_STATIONARY_MARKED_ACCESS_ITINERARY", .openGoal, [117, 98, 121], []⟩,
  ⟨"KKL_STATIONARY_FINAL_COMPONENT_REALIZATION", .ledgerProved, [117, 55, 98], []⟩,
  ⟨"KKL_STATIONARY_DEGREE_TWO_CORRECTION", .ledgerProved, [123], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_CORRIDOR_CONFINEMENT", .openGoal, [120, 122, 124], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_COLLAR_DECK_NONCOLLISION", .openGoal, [122, 125, 124], []⟩,
  ⟨"KKL_STATIONARY_TWO_SIDED_WAVE_NONCOLLISION", .openGoal, [120, 122, 125, 126, 124], []⟩,
  ⟨"KKL_STATIONARY_POINTWISE_TWO_PATH_BREAK", .openGoal, [127], []⟩,
  ⟨"KKL_STATIONARY_FINAL_FIXED_COMPONENT_EXIT", .openGoal, [123, 122, 128], []⟩,
  ⟨"KKL_STATIONARY_TYPED_BOUNDED_DEGREE_PUSHFORWARD", .openGoal, [129, 124, 30], []⟩,
  ⟨"KKL_PARABOLIC_WAVE_STATIONARY_PROOF_REPAIR", .openGoal, [95, 128, 129, 130], []⟩,
  ⟨"KKL_PARABOLIC_WAVE_AMPLIFICATION", .openGoal, [85, 131], []⟩,
  ⟨"FINITE_HORIZON_KKL_WAVE_REDUCTION", .ledgerProved, [56, 57, 58, 86, 87], [132]⟩,
  ⟨"FINITE_INVERSE_TREE_FAN_SATURATION", .ledgerProved, [53, 79], []⟩,
  ⟨"FORWARD_HULL_COMPONENT_NO_GO", .ledgerProved, [], []⟩,
  ⟨"SATURATED_SEED_FOREST", .ledgerProved, [50, 53], []⟩,
  ⟨"ROOT_PULLBACK_FOREST_EQUIVALENCE", .ledgerProved, [136, 53], []⟩,
  ⟨"CRITICAL_VALUE_CORRIDOR_CRITERION", .ledgerProved, [137, 53], []⟩,
  ⟨"FINITE_OBSTACLE_FORWARD_CLOSURE", .ledgerProved, [136, 57], []⟩,
  ⟨"FINITE_FAN_RIBBON_PULLBACK", .ledgerProved, [136, 134], []⟩,
  ⟨"ENDPOINT_BIRTH_ACCOUNTING", .ledgerProved, [140], []⟩,
  ⟨"LOCAL_CARRIER_EQUALITY_NO_BIRTH", .ledgerProved, [140, 141], []⟩,
  ⟨"ATTACHMENT_SUPPORT_REDUCTION", .ledgerProved, [15, 141, 142], []⟩,
  ⟨"CORRIDOR_ATTACHMENT_TRANSPORT", .ledgerProved, [138, 143], []⟩,
  ⟨"UNIVALENT_CARRIER_PAIR_TRANSPORT", .ledgerProved, [138, 144], []⟩,
  ⟨"ATTACHMENT_FREE_ANCHOR_UNDERDETERMINATION", .ledgerProved, [], []⟩,
  ⟨"FINITE_ATTACHMENT_ORBIT_CLOSURE", .ledgerProved, [143, 144], []⟩,
  ⟨"INTERFACE_PROOF_USE_INVENTORY", .ledgerProved, [], []⟩,
  ⟨"HORIZON_FIRST_INVENTORY_AUDIT", .ledgerProved, [148], []⟩,
  ⟨"RESOLVED_FINITE_WAVE_HORIZON_COMPILER", .ledgerProved, [149], []⟩,
  ⟨"KKL_NATIVE_WAVE_HORIZON_CONTROL", .ledgerProved, [150], [85]⟩,
  ⟨"RETURN_PATH_LANGUAGE", .ledgerProved, [], []⟩,
  ⟨"FORWARD_COHERENT_COMPLEMENT_PAIR", .ledgerProved, [49, 57], []⟩,
  ⟨"PRIME_END_MARKING_ACTION_CRITERION", .ledgerProved, [48], []⟩,
  ⟨"MARKED_PAIR_ENLARGEMENT_NATURALITY", .ledgerProved, [154], []⟩,
  ⟨"RETURN_BASE_UNDERDETERMINATION", .ledgerProved, [], []⟩,
  ⟨"NATIVE_PRINCIPAL_NEST_RETURN_ATLAS", .ledgerProved, [19, 48], []⟩,
  ⟨"ISOTOPY_CLASS_RETURN_UNDERDETERMINATION", .ledgerProved, [], []⟩,
  ⟨"FIRST_DECORATION_SCALE_ESCAPE_ATLAS", .ledgerProved, [20, 48], []⟩,
  ⟨"CRITICAL_BASE_CYCLE_EXCLUSION", .ledgerProved, [20, 159], []⟩,
  ⟨"DECORATION_FAN_GROWTH", .ledgerProved, [20], []⟩,
  ⟨"NATIVE_HUBBARD_SUBTREE_FUNCTORIALITY", .ledgerProved, [21], []⟩,
  ⟨"TERMINAL_CYCLE_HUBBARD_ANCHOR", .ledgerProved, [21, 162, 160], []⟩,
  ⟨"TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS", .ledgerProved, [163, 106], []⟩,
  ⟨"TERMINAL_LC_NATIVE_HUBBARD_CARRIER_PROPER", .ledgerProved, [21, 163], []⟩,
  ⟨"TERMINAL_RELATIVE_COVER_SUBGROUP_ALIGNMENT", .ledgerProved, [164, 20], []⟩,
  ⟨"TERMINAL_K1_EXTERIOR_PUZZLE_VERTEX_CANDIDATE_SET", .ledgerProved, [160, 20], []⟩,
  ⟨"TERMINAL_K1_TO_K0_PATH_PUZZLE_VERTEX_CANDIDATES", .ledgerProved, [167, 163], []⟩,
  ⟨"PUZZLE_VERTEX_EXTERIOR_COMPONENT_INJECTIVITY", .ledgerProved, [20], []⟩,
  ⟨"TERMINAL_K1_UNIQUE_PUZZLE_VERTEX_ANCHOR", .ledgerProved, [167, 168, 169], []⟩,
  ⟨"KL_TILE_INTERIOR_HOMOGENEOUS_TRACE", .ledgerProved, [20], []⟩,
  ⟨"TERMINAL_ANCHOR_COMPACT_HALF_COLLARS", .ledgerProved, [170, 171], []⟩,
  ⟨"TERMINAL_PROPER_ACCESS_CHANNEL_ATLAS", .ledgerProved, [166, 172], []⟩,
  ⟨"KL_PSEUDOPIECE_CONFORMAL_IDEAL_BOUNDARY", .ledgerProved, [20], []⟩,
  ⟨"DIRECT_DECORATION_PULLBACK_COMPACTIFICATION", .ledgerProved, [20, 159, 160], []⟩,
  ⟨"DIRECT_DECORATION_BIGRADED_KL_STAGE_GRID", .ledgerProved, [159, 175, 174], []⟩,
  ⟨"FINITE_GRID_AND_TERMINAL_KL_PSEUDOPIECE_CONFORMAL_IDEAL_BOUNDARY", .ledgerProved, [174, 176, 160], []⟩,
  ⟨"TERMINAL_LOCAL_CHANNEL_TO_KL_WELDING", .ledgerProved, [166, 173, 177], []⟩,
  ⟨"TERMINAL_KL_FINITE_SIDE_REFINEMENT", .ledgerProved, [178, 177], []⟩,
  ⟨"TERMINAL_FINAL_ROOT_COVER_OBSTACLE_DECOMPOSITION", .ledgerProved, [164, 166], []⟩,
  ⟨"TERMINAL_CERTIFIED_CHANNEL_FINAL_ROOT_STABILITY", .ledgerProved, [173, 178, 180], []⟩,
  ⟨"TERMINAL_OUTER_SEAM_DECK_NORMALIZATION", .ledgerProved, [166, 20], []⟩,
  ⟨"TERMINAL_SEAM_LIFT_END_PROPERNESS", .ledgerProved, [182, 166], []⟩,
  ⟨"TERMINAL_KL_FINITE_ENDPOINT_FIVE_WAY_CLASSIFICATION", .ledgerProved, [183, 177], []⟩,
  ⟨"DENSE_ONE_GATE_HAIR_ACCESS_NO_GO", .ledgerProved, [16], []⟩,
  ⟨"TERMINAL_ACCESS_SURVIVAL_EQUIVALENCE", .ledgerProved, [166, 172, 173, 179, 181], []⟩,
  ⟨"TERMINAL_FORWARD_INVARIANT_CARRIER_DENSE_OBSTACLE_NO_GO", .ledgerProved, [26, 23, 106, 186, 165], []⟩,
  ⟨"TERMINAL_KL_ORDERED_MULTICURVE_OVERFLOW", .ledgerProved, [], []⟩,
  ⟨"TERMINAL_KL_SUBMULTICURVE_OVERFLOW_TRANSFER", .ledgerProved, [20, 188], []⟩,
  ⟨"KKL_FIXED_END_ACCESS_TYPE_OBSTRUCTION", .ledgerProved, [27], []⟩,
  ⟨"KKL_ACCESS_SEEDED_MAXIMAL_LIFT_MEASURABILITY", .ledgerProved, [], []⟩,
  ⟨"KKL_BROAD_WAVE_PUSHFORWARD_COUNTEREXAMPLE", .ledgerProved, [28], []⟩,
  ⟨"KKL_STATIONARY_EXACT_OCCURRENCE_SERIES_CONDUCTANCE", .ledgerProved, [28], []⟩,
  ⟨"KKL_WAVE_PUSHFORWARD_UNIFORM_PACKET_CONSTANT", .openGoal, [29, 192], []⟩,
  ⟨"KKL_STATIONARY_CONDITIONAL_PAIRED_WAVE_RESPONSE_ALGEBRA", .ledgerProved, [193], [194]⟩,
  ⟨"KKL_FIXED_END_WAD_SPLIT_FINITE_SELECTOR", .ledgerProved, [27], []⟩,
  ⟨"KKL_STATIONARY_SURVIVOR_PARTITION_AND_POINTWISE_SWITCH", .ledgerProved, [92, 116], []⟩,
  ⟨"KKL_STATIONARY_ABSTRACT_FINITE_ROUTE_EXIT_SCHEMA", .ledgerProved, [197, 188], []⟩,
  ⟨"KKL_STATIONARY_CONDITIONAL_VERTICAL_PACKET_CHARGE", .ledgerProved, [197], []⟩,
  ⟨"KKL_STATIONARY_COLLAR_EXIT_OVERFLOW", .ledgerProved, [118, 188], []⟩,
  ⟨"KAHN_QUALITATIVE_COLLAR_VERTICAL_CHARGE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"KKL_STATIONARY_QUANTITATIVE_DEFECT_BOUND", .openGoal, [116, 200, 124], []⟩,
  ⟨"KKL_STATIONARY_QSDB_SUFFICIENCY", .ledgerProved, [124], [202]⟩,
  ⟨"KKL_STATIONARY_MONOTONE_FULL_LIFT_IDENTIFICATION", .openGoal, [21, 103, 98], []⟩,
  ⟨"KKL_STATIONARY_MONOTONE_FULL_LIFT_IMPLIES_MCI", .ledgerProved, [108, 105], [204]⟩,
  ⟨"KKL_STATIONARY_SMALL_JULIA_POINT_COLLAPSE_OBSTRUCTION", .ledgerProved, [21, 23, 106, 24, 25], []⟩,
  ⟨"KKL_STATIONARY_LC_LINE1598_REPAIR", .ledgerProved, [107, 113], []⟩,
  ⟨"KKL_STATIONARY_OFF_BY_ONE_PASS_THROUGH_REDUCTION", .ledgerProved, [], [128]⟩,
  ⟨"PQL_RAW_UNTAGGED_PATH_IMAGE_COLLISION", .ledgerProved, [], []⟩,
  ⟨"PQL_WAVE_TO_WAVE_UNTAGGED_PATH_IMAGE_COLLISION", .ledgerProved, [209], []⟩,
  ⟨"TERMINAL_WAVE_CREST_TO_KL_WIDTH_CONDITIONAL", .ledgerProved, [188, 20], []⟩,
  ⟨"FINITE_EXACT_CANTOR_ENCODING_OBSTRUCTION", .ledgerProved, [], []⟩,
  ⟨"FINITE_QUOTIENT_OBSERVABILITY_CRITERION", .ledgerProved, [], []⟩,
  ⟨"NESTED_FULL_PACKET_NONSEPARATION", .ledgerProved, [16], []⟩,
  ⟨"DIRECT_DECORATION_FULL_FIBERS", .ledgerProved, [175], []⟩,
  ⟨"DIRECT_DECORATION_GLOBAL_NONSEPARATION", .ledgerProved, [215, 214], []⟩,
  ⟨"DIRECT_DECORATION_GAP_CELL_ATLAS", .ledgerProved, [175], []⟩,
  ⟨"DIRECT_DECORATION_FINITE_PACKET_REPLACEMENT", .ledgerProved, [216, 217, 214], []⟩,
  ⟨"PROPER_PROTECTED_IMPRESSION_EXPOSURE", .ledgerProved, [], []⟩,
  ⟨"PROTECTED_REGULATED_CONNECTOR_REALIZATION", .ledgerProved, [], []⟩,
  ⟨"PROTECTED_FREE_COMPONENT_CRITERION", .ledgerProved, [220], []⟩,
  ⟨"DIRECT_DECORATION_FINITE_PROTECTED_CARRIER", .ledgerProved, [218, 219, 221, 220], []⟩,
  ⟨"PULLBACK_GAP_ENLARGEMENT_NATURALITY", .ledgerProved, [175], []⟩,
  ⟨"CRITICAL_CUT_POINTWISE_CONSERVATION", .ledgerProved, [], []⟩,
  ⟨"PROPER_COMMUTING_SQUARE_DEGREE_LAW", .ledgerProved, [], []⟩,
  ⟨"LOCAL_OFF_CRITICAL_CYLINDER_SQUARE", .ledgerProved, [], []⟩,
  ⟨"RETIMED_FINITE_CYLINDER_PAIR", .ledgerProved, [175], []⟩,
  ⟨"CRITICALITY_LOCATION_SWAP_NO_GO", .ledgerProved, [], []⟩,
  ⟨"CRITICAL_TIME_SHEAR_NO_GO", .ledgerProved, [], []⟩,
  ⟨"STAGEWISE_CRITICAL_WORD_LADDER", .ledgerProved, [225], []⟩,
  ⟨"QUADRATIC_JORDAN_BASE_CHANGE_DICHOTOMY", .ledgerProved, [], []⟩,
  ⟨"PLANAR_CRITICAL_SPINE_TELESCOPE_COMPILER", .ledgerProved, [231], []⟩,
  ⟨"FINITE_PLANAR_TELESCOPE_IDENTITY", .ledgerProved, [232, 224], []⟩,
  ⟨"PLANAR_END_COLLAPSE_NO_GO", .ledgerProved, [175], []⟩,
  ⟨"NORMALIZED_RETIMED_GERM_CONSTANCY", .ledgerProved, [227], []⟩,
  ⟨"NORMALIZED_END_DIRECT_LIMIT", .ledgerProved, [235], []⟩,
  ⟨"DEPTH_GRADED_CYLINDER_MATERIALIZATION", .ledgerProved, [227], []⟩,
  ⟨"FINITE_ELECTRODE_RESPONSE", .ledgerProved, [], []⟩,
  ⟨"END_CHART_OBSERVABLE_INVARIANCE", .ledgerProved, [236, 238], []⟩,
  ⟨"SERIAL_EXHAUSTION_RESISTANCE_BOUND", .ledgerProved, [], []⟩,
  ⟨"SCALAR_NECK_TRACE_MODE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"FULL_TRACE_RECTANGLE_DTN", .ledgerProved, [], []⟩,
  ⟨"TRACE_RESPONSE_SEMIGROUP", .ledgerProved, [242], []⟩,
  ⟨"EQUIPOTENTIAL_COLLAPSE_CRITERION", .ledgerProved, [242], []⟩,
  ⟨"SHORTED_EQUIPOTENTIAL_NODAL_RESPONSE", .ledgerProved, [244, 243], []⟩,
  ⟨"TRACE_RENORMALIZED_NECK_ESTIMATE", .ledgerProved, [242], []⟩,
  ⟨"END_TRACE_RESPONSE_COMPACTIFICATION", .ledgerProved, [246], []⟩,
  ⟨"HILBERT_TRACE_GLUE_CALCULUS", .ledgerProved, [], []⟩,
  ⟨"TRACE_STABLE_STRICT_TRANSITION_TRANSFER", .ledgerProved, [246, 248], []⟩,
  ⟨"PULLED_EQUIPOTENTIAL_SERIAL_RECTANGLE_NO_GO", .ledgerProved, [175], []⟩,
  ⟨"ACTIVE_INACTIVE_PHYSICAL_CELL", .ledgerProved, [], []⟩,
  ⟨"ATTACHMENT_ARC_OPEN_ATOM_REFINEMENT", .ledgerProved, [], []⟩,
  ⟨"REGULAR_INTERFACE_FIBER_PRODUCT_RESPONSE", .ledgerProved, [], []⟩,
  ⟨"FINITE_TAME_CONTACT_OVERLAY_RESPONSE", .ledgerProved, [253], []⟩,
  ⟨"INFIMUM_PUSHFORWARD_FUNCTORIALITY", .ledgerProved, [], []⟩,
  ⟨"CLOSED_FORM_PUSHFORWARD_NO_GO", .ledgerProved, [255], []⟩,
  ⟨"FIXED_STANDARD_NECK_MULTIPORT_COMPACTIFICATION", .ledgerProved, [246, 248], []⟩,
  ⟨"QUADRATIC_PRIMITIVE_ROOT_PARABOLIC_NONDEGENERACY", .ledgerProved, [3], []⟩,
  ⟨"FIXED_MODULUS_AMBIENT_END_NO_GO", .ledgerProved, [], []⟩,
  ⟨"SERIAL_ANNULUS_SINGLETON_BRIDGE", .ledgerProved, [], []⟩,
  ⟨"MULTIPORT_TRACE_GAUGE_AND_STRICTNESS_NO_GO", .ledgerProved, [242], []⟩,
  ⟨"WOT_WELDING_ALGEBRA_NO_GO", .ledgerProved, [], []⟩,
  ⟨"DYADIC_BOTTCHER_EXTERNAL_TRACE_ISOMETRY", .ledgerProved, [175], []⟩,
  ⟨"BINARY_DIRECT_DECORATION_NESTED_SEPARATOR_CALCULUS", .ledgerProved, [175, 253, 254], []⟩,
  ⟨"FIXED_BLOCK_BINARY_CONTACT_AUTOMATON", .ledgerProved, [20, 175, 264], []⟩,
  ⟨"FIXED_KKL_PAIR_STATE_MOMENT_FACTORIZATION", .ledgerProved, [12, 34], []⟩,
  ⟨"FINITE_LINEAR_LABEL_MARKING_ENUMERATOR", .ledgerProved, [], []⟩,
  ⟨"PULL_PUSH_WELDING_WORD_COMPOSITION_NO_GO", .ledgerProved, [], []⟩,
  ⟨"DEGREE_ONE_ANNULUS_IMMERSION_INJECTIVITY_NO_GO", .ledgerProved, [], []⟩,
  ⟨"KAHN_ANNULUS_GLOBAL_INJECTIVITY_NO_GO", .ledgerProved, [], []⟩,
  ⟨"PSI_QL_GLOBAL_INJECTIVITY_NO_GO", .ledgerProved, [], []⟩,
  ⟨"KL_LOCALIZATION_SUBGROUP_REFLECTION_CRITERION", .ledgerProved, [20], []⟩,
  ⟨"KL_TILE_INJECTIVITY_BASE_ANNULUS_REDUCTION", .ledgerProved, [20], []⟩,
  ⟨"KL_CANONICAL_LOCALIZATION_FORCED_COLLISION", .ledgerProved, [272, 273], []⟩,
  ⟨"KL_LOCALIZATION_SHEET_RESOLUTION_FACTORIZATION", .ledgerProved, [272, 274], []⟩,
  ⟨"KAHN_ITERATE_COMPLEMENTARY_COMPONENT_ALIGNMENT", .ledgerProved, [274, 275], []⟩,
  ⟨"RESOLVED_INTERMEDIATE_RELATIVE_IDEAL_BOUNDARY", .ledgerProved, [275, 276], []⟩,
  ⟨"CANONICAL_KL_WHOLE_TILE_CORRESPONDENCE_NO_GO", .ledgerProved, [275, 174, 277], []⟩,
  ⟨"TILE_INJECTIVITY_GLUE_EMBEDDING_CRITERION", .ledgerProved, [20], []⟩,
  ⟨"EMBEDDED_DISK_ACCESSIBLE_FOOTPRINT_THEOREM", .ledgerProved, [15], []⟩,
  ⟨"FINITE_HORIZON_KAHN_COLLAR_EMBEDDING", .ledgerProved, [20, 273, 279, 280], []⟩,
  ⟨"CANONICAL_KL_RESTRICTED_INTERFACE_CLASSIFICATION", .ledgerProved, [275, 276, 277, 278, 281], []⟩,
  ⟨"FULL_KL_PSEUDOPIECE_MAXIMAL_LIFT_PROPERNESS", .ledgerProved, [282, 174, 15], []⟩,
  ⟨"PARAMETRIZED_PULLBACK_KKL_EXHAUSTION_NO_GO", .ledgerProved, [282, 283, 15], []⟩,
  ⟨"FINITE_BINDER_PROOF_USE_LEDGER_COMPILER", .ledgerProved, [148, 284], []⟩,
  ⟨"KKL_BOUNDED_VISITS_ARITHMETIC_AFTER_GROWTH", .ledgerProved, [], [85]⟩,
  -- PR #287 referee: route dead, obligation remains open. The two exact archived
  -- occurrence ownership obstructions are no_total_endpoint_boundary_selector and
  -- no_label_factored_source_selector in KKLSourceOccurrenceCover.lean.
  ⟨"KKL_NATIVE_WAVE_WANDERERS_QUERY_SCHEMA_BOUNDARY_MAP", .openGoal, [285, 84, 15, 284], []⟩,
  ⟨"KKL_WANDERERS_THEOREM_COMPLETE_REPAIR", .openGoal, [287], []⟩,
  ⟨"KKL_LOCALIZED_WANDERERS_ROUTE_REALIZATION_CERTIFICATE", .openGoal, [287], []⟩,
  ⟨"KKL_LOCALIZED_WANDERERS_APPLICATION_REDUCTION", .ledgerProved, [84], [288, 289]⟩,
  ⟨"ONE_DIMENSIONAL_CYLINDER_STAGE_COLLAPSE_NO_GO", .ledgerProved, [176], []⟩,
  ⟨"DIRECT_DECORATION_COMPONENT_ADDRESS_FINITE_PHASE_SKELETON", .ledgerProved, [175, 176], []⟩,
  ⟨"CARRIER_ACCESS_TO_KL_MULTICURVE_BRIDGE", .ledgerProved, [176, 177], []⟩,
  ⟨"TERMINAL_ANCHOR_NOT_SMALL_JULIA_VERTEX", .ledgerProved, [170, 163, 20], []⟩,
  ⟨"DIRECT_DECORATION_WAVE_PROOF_USE_LEDGER", .openGoal, [149, 148, 284, 285, 287], []⟩,
  ⟨"TERMINAL_LOCAL_KL_KKL_ALIGNMENT_RECORD", .ledgerProved, [170, 166, 182], [295]⟩,
  ⟨"TERMINAL_SEAM_NORMALIZED_PATH_LIFT", .ledgerProved, [296, 166, 182], []⟩,
  ⟨"TERMINAL_ANCHOR_COLLAR_OR_RESTRICTION_OBSTRUCTION", .ledgerProved, [296, 170, 294, 172, 166, 297, 183, 184, 173, 180, 177, 284], []⟩,
  ⟨"NONPROPER_LABEL_HULL_PULLBACK_NO_GO", .ledgerProved, [], []⟩,
  ⟨"GENERAL_ANNULUS_IMMERSION_LOWER_STRIP_NO_GO", .ledgerProved, [], []⟩,
  ⟨"COMMON_COORDINATE_NESTED_ANNULUS_OUTER_CAP", .ledgerProved, [279, 174, 280], []⟩,
  ⟨"END_BLOWUP_PROJECTION_NO_GO", .ledgerProved, [234], []⟩,
  ⟨"FIXED_ITERATE_END_FIBER_EXTENSION", .ledgerProved, [], []⟩,
  ⟨"FINITE_CYLINDER_COMMUTING_ITERATE_LIFT", .ledgerProved, [], []⟩,
  ⟨"FIXED_BASE_CONNECTED_IMAGE_TARGET_UNIQUENESS", .ledgerProved, [], []⟩,
  ⟨"INTERIOR_PULLBACK_COMPONENT_FORCING", .ledgerProved, [304, 305], []⟩,
  ⟨"FUTURE_OBSERVABLE_COMPACTIFICATION", .ledgerProved, [], []⟩,
  ⟨"FUTURE_FAITHFUL_END_TOPOLOGY", .ledgerProved, [307], []⟩,
  ⟨"VIRTUAL_PROOF_USE_TRACE_SELECTOR", .ledgerProved, [308], []⟩,
  ⟨"DEMAND_CLOSED_RETURN_ATLAS_COMPILER", .ledgerProved, [152], []⟩,
  ⟨"RETURN_ATLAS_ENLARGEMENT_NATURALITY", .ledgerProved, [310], []⟩,
  ⟨"FINITE_GEOMETRIC_SATURATION", .ledgerProved, [], []⟩,
  ⟨"CONNECTED_CARRIER_NO_MINIMUM", .ledgerProved, [], []⟩,
  ⟨"QUADRATIC_PROTECTED_ACCESS_COLLISION", .ledgerProved, [138, 312], []⟩,
  ⟨"AUGMENTED_ATOM_COMMON_DOMAIN", .ledgerProved, [16, 221], []⟩,
  ⟨"AUGMENTED_PACKET_CLOSURE_AUDIT", .ledgerProved, [], []⟩,
  ⟨"CELLWISE_PACKET_PORT_CERTIFICATE", .ledgerProved, [316, 315], []⟩,
  ⟨"PARALLEL_REPLICATION_CRITERION", .ledgerProved, [], []⟩,
  ⟨"TOPOLOGY_REPLICATION_NO_GO", .ledgerProved, [65], []⟩,
  ⟨"CONDITIONAL_TREE_REPLICATION_CALIBRATION", .ledgerProved, [75, 63, 318, 73], []⟩,
  ⟨"DISCOUNTED_DUHAMEL", .ledgerProved, [], []⟩,
  ⟨"DISCOUNTED_ENTROPY_ABSORPTION", .ledgerProved, [321], []⟩,
  ⟨"ENTROPY_THRESHOLD_NO_GO", .ledgerProved, [321], []⟩,
  ⟨"CHART_CYCLE_OBSTRUCTION", .ledgerProved, [], []⟩,
  ⟨"RESPONSE_GLUE_CALCULUS", .ledgerProved, [], []⟩,
  ⟨"PORT_FUTURE_CLOSURE_NO_GO", .ledgerProved, [238], []⟩,
  ⟨"WAD_DOMINATION_RESPONSE", .ledgerProved, [325], []⟩,
  ⟨"FIXED_BLOCK_SPECTRAL_COMPARISON", .ledgerProved, [238, 325], []⟩,
  ⟨"VALUE_RESPONSE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"VALUE_FEATURE_ROWSPACE", .ledgerProved, [], []⟩,
  ⟨"PRIMITIVE_VALUE_AFFINE_CONTRACTION", .ledgerProved, [12, 34], []⟩,
  ⟨"CLONED_VALUE_BLOCK_CONTRACTION", .ledgerProved, [12, 34, 36], []⟩,
  ⟨"PRIMITIVE_INTEGER_ENTROPY_GAP", .ledgerProved, [], []⟩,
  ⟨"VARIABLE_CLONE_BLOCK_CONTRACTION", .ledgerProved, [12, 34, 36, 333], []⟩,
  ⟨"PERTURBED_CLONE_CONTRACTION", .ledgerProved, [36, 333], []⟩,
  ⟨"BOUNDED_ENTROPY_EIGENCONE", .ledgerProved, [36, 333], []⟩,
  ⟨"UNBOUNDED_DIMENSION_ENTROPY_NO_GO", .ledgerProved, [], []⟩,
  ⟨"EXACT_CORRIDOR_CLONE_CRITERION", .ledgerProved, [], []⟩,
  ⟨"ENDPOINT_DEFECT_ABSORPTION", .ledgerProved, [338], []⟩,
  ⟨"FINITE_CORRIDOR_CLONE_UNION", .ledgerProved, [338], []⟩,
  ⟨"CROSS_SECTION_DAG_EQUIVALENCE", .ledgerProved, [], []⟩,
  ⟨"CLONE_STRONG_CONNECTIVITY", .ledgerProved, [], []⟩,
  ⟨"ROBUST_CLONE_PRIMITIVITY", .ledgerProved, [342], []⟩,
  ⟨"PRIMITIVE_BASE_CLONE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"FINITE_STATE_CORRIDOR_CERTIFICATE", .ledgerProved, [338, 339, 340, 341, 343], []⟩,
  ⟨"FINITE_STATE_CORRIDOR_VALUE_COROLLARY", .ledgerProved, [345, 12, 34, 334], []⟩,
  ⟨"FRAMED_RETURN_SPECTRAL_INVARIANCE", .ledgerProved, [], []⟩,
  ⟨"PERMUTATION_COCYCLE_GAUGE", .ledgerProved, [], []⟩,
  ⟨"IRREDUCIBLE_TRANSFER_ENTROPY_DICHOTOMY", .ledgerProved, [], []⟩,
  ⟨"ZERO_ENTROPY_SHEAR_NORMAL_FORM", .ledgerProved, [349], []⟩,
  ⟨"DEFECT_RUN_DECOMPOSITION", .ledgerProved, [348], []⟩,
  ⟨"ZERO_ENTROPY_SHEAR_NO_GO", .ledgerProved, [], []⟩,
  ⟨"BOOLEAN_SUPPORT_FUNCTOR", .ledgerProved, [], []⟩,
  ⟨"SUPPORT_AUTOMATON_PUMPING", .ledgerProved, [353], []⟩,
  ⟨"BOUNDED_BRANCH_SUPPORT_WITNESS", .ledgerProved, [354, 349, 347], []⟩,
  ⟨"FUTURE_EQUIVALENCE_AUTOMATON", .ledgerProved, [], []⟩,
  ⟨"FINITE_HORIZON_LANGUAGE_NO_GO", .ledgerProved, [356], []⟩,
  ⟨"BOUNDED_MEMORY_AUTOMATON", .ledgerProved, [356], []⟩,
  ⟨"COUNTER_SAFE_PUMPING", .ledgerProved, [], []⟩,
  ⟨"MEMORY_PROJECTION_PUMPING_NO_GO", .ledgerProved, [359, 357], []⟩,
  ⟨"ADDITIVE_COUNTER_MEMORY_NO_GO", .ledgerProved, [357], []⟩,
  ⟨"REVERSE_WORD_STACK_MODEL", .ledgerProved, [356], []⟩,
  ⟨"DISCRETE_SIDE_DATA_COMPACTNESS_NO_GO", .ledgerProved, [], []⟩,
  ⟨"COUNTABLE_FOLLOWER_STONE_COMPACTIFICATION", .ledgerProved, [], []⟩,
  ⟨"SOURCE_FUTURE_QUOTIENT", .ledgerProved, [356], []⟩,
  ⟨"MARKOV_SIGNATURE_AUTOMATON", .ledgerProved, [365], []⟩,
  ⟨"WAD_TRANSPORT_QUOTIENT_CRITERION", .ledgerProved, [], []⟩,
  ⟨"WAD_FUTURE_OBSERVABILITY", .ledgerProved, [], []⟩,
  ⟨"PURE_CORRIDOR_MACRO", .ledgerProved, [], []⟩,
  ⟨"COUNTER_STACK_SAFE_LOOP", .ledgerProved, [359], []⟩,
  ⟨"H3_SYMBOLIC_SIDE_COMPACTNESS", .ledgerProved, [307], []⟩,
  -- PR #293 referee: route dead; obligation remains open. For any quadratic polynomial f_c
  -- with filled Julia set K_c of empty interior, any finite sequence of compact packets
  -- P_0,...,P_N contained in K_c with finitely many connected components, N>0, P_N=P_0 and
  -- P_0 having at least two connected components, and any positive integer clocks m_j, if
  -- f_c^{m_j}(P_j) is contained in P_{j+1} for every 0 ≤ j < N, then for some j an entire
  -- connected component of (f_c^{m_j})^{-1}(P_{j+1}) is disjoint from P_j. Neither
  -- stationary nor cyclic finite full-physical obstacle synchronization (KL canonical
  -- localization, §9(2)) can retain the separated primitive marks and cover every pulled
  -- obstacle component. Only that route is excluded; the selected-relative-cover obligation
  -- remains open.
  -- Evidence: TelescopeObstacleSynchronization.cyclic_packet_has_excess;
  -- contributions/telescope_obstacle_synchronization_20261128/NOTE.md.
  -- Referee: https://github.com/dovvnloading/loops-research-archive/pull/293#issuecomment-7248820633
  ⟨"MAPPING_TELESCOPE", .openGoal, [232, 58, 57], []⟩,
  ⟨"FINITE_HORIZON_ASSEMBLY", .openGoal, [372, 233, 154, 155], []⟩,
  ⟨"H1_FINITE_HORIZON_INFLATION", .openGoal, [48, 49, 50, 51, 52, 54, 372, 55, 56, 57, 58, 373, 59, 60, 61], []⟩,
  ⟨"H1_CELL_TREE_EXTRACTION", .openGoal, [74, 319], []⟩,
  ⟨"H1_ANALYTIC_ACCESS_REALIZATION", .openGoal, [375, 374, 9, 75, 318, 73], []⟩,
  ⟨"H1_MARKED_CONSTRUCTION", .openGoal, [37, 40, 41, 42, 374, 67, 75, 318, 319, 320, 375, 376], []⟩,
  ⟨"KKL_STATIONARY_TWO_PULLBACK_PASS_THROUGH", .openGoal, [127, 208, 121], []⟩,
  ⟨"KKL_STATIONARY_FINAL_PASS_THROUGH_PATH_EXTRACTION", .openGoal, [127, 378, 123], []⟩,
  ⟨"KKL_STATIONARY_FINAL_INCIDENCE_REFINEMENT", .openGoal, [127, 378, 123, 124, 379, 295], []⟩,
  ⟨"KKL_STATIONARY_NESTED_INCIDENCE_ORDER", .openGoal, [380], []⟩,
  ⟨"KKL_STATIONARY_FIXED_PAIR_PROPER_RESTRICTION", .openGoal, [380, 381, 295, 284], []⟩,
  ⟨"TERMINAL_STATIONARY_RESTRICTION_KL_PUZZLE_SELECTOR", .openGoal, [382, 170, 166, 297], []⟩,
  ⟨"TERMINAL_WAVE_KL_CONNECTING_SUBFAMILY", .openGoal, [295, 170, 189, 382, 383], []⟩,
  ⟨"TERMINAL_WAVE_CREST_TO_KL_SKIPPING_BINDER", .openGoal, [384, 170, 166, 297, 181, 211], []⟩,
  ⟨"TERMINAL_KL_SUBMULTICURVE_BINDER_SELECTOR", .openGoal, [384, 385, 189, 295], []⟩,
  ⟨"TERMINAL_TAGGED_ENDPOINT_ACCESS_MATCH", .openGoal, [170, 297, 184, 295], []⟩,
  ⟨"WAVE_TO_KL_ADDRESS_ACCESS_SELECTOR", .openGoal, [292, 293, 177, 296, 178, 181, 187, 384, 386, 387, 298, 295], []⟩,
  ⟨"DIRECT_DECORATION_CANONICAL_KL_STAGE_ALIGNMENT", .openGoal, [295, 176, 291, 388, 282, 175, 174], []⟩,
  ⟨"DIRECT_DECORATION_RELATION_PROPER_PATH_END_INTERVAL_CLASSIFICATION", .openGoal, [389, 283, 284, 15, 277, 174, 299, 154], []⟩,
  ⟨"DIRECT_DECORATION_CANONICAL_KL_RELATION_PROPER_END_RESPONSE", .openGoal, [390, 34, 329, 330, 327, 326, 248], []⟩,
  ⟨"DIRECT_DECORATION_OUTER_CAP_FOOTPRINT", .openGoal, [274, 275, 276, 277, 278, 282, 174, 300, 391], []⟩,
  ⟨"DIRECT_DECORATION_FINAL_ROOT_RELATION_NO_BIRTH", .openGoal, [390, 275, 223, 155, 311], []⟩,
  ⟨"DIRECT_DECORATION_PSEUDO_PIECE_PATH_LIFT_EXHAUSTION", .openGoal, [274, 275, 276, 299, 174, 278, 282, 392, 393], []⟩,
  ⟨"DIRECT_DECORATION_ALL_DEPTH_CONTACT_CLOSURE", .openGoal, [175, 251, 252, 264, 265, 267, 274, 275, 394], []⟩,
  ⟨"FINITE_LIVE_COMMON_REFINEMENT_FRONTIER", .openGoal, [395, 256], []⟩,
  ⟨"DIRECT_DECORATION_TRACE_WELDING_COMPACTNESS", .openGoal, [175, 395, 253, 257, 262, 263, 268], []⟩,
  ⟨"DIRECT_DECORATION_TRACE_COLLAR_REALIZATION", .openGoal, [175, 171, 223, 240, 242, 250, 251, 252, 253, 259, 260, 261, 395, 396, 397, 267, 268], []⟩,
  ⟨"END_PLUMBING_TRACE_RESPONSE_CONTROL", .openGoal, [238, 240, 241, 242, 243, 244, 246, 247, 248, 249, 257, 260, 261, 262, 398, 395, 396, 397], []⟩,
  ⟨"H2_RESPONSE_REALIZATION", .openGoal, [376, 325, 238, 326, 327, 328, 71, 18, 63, 399], []⟩,
  ⟨"H2_VIRTUAL_CORE_COCYCLE_REALIZATION", .openGoal, [375, 376, 374, 347, 34], []⟩,
  ⟨"H2_UNIFORM_CORE_WAD_DIMENSION", .openGoal, [401, 367, 368, 337], []⟩,
  ⟨"H2_VIRTUAL_CORRIDOR_GRAPH_REALIZATION", .openGoal, [376, 401, 402, 34, 9, 338, 339, 340, 341, 343, 344, 345, 337], []⟩,
  ⟨"H2_VIRTUAL_CLONE_REALIZATION", .openGoal, [403, 34, 35, 36, 333, 334, 335, 336, 337, 327], []⟩,
  ⟨"H2_UNIFORM_COUNTER_FOLLOWER", .openGoal, [375, 376, 374, 401, 356, 357, 358, 359, 360, 361, 362, 370], []⟩,
  ⟨"H2_MEMORY_SAFE_PUMPING_COMPILATION", .openGoal, [405, 360, 369, 370], []⟩,
  ⟨"H2_VIRTUAL_SUPPORT_AUTOMATON", .openGoal, [375, 376, 374, 405, 402, 406, 365, 366, 367, 368, 369, 370, 347, 353, 354, 355, 350, 352, 34, 401], []⟩,
  ⟨"H2_VIRTUAL_TRANSFER_TRICHOTOMY", .openGoal, [376, 407, 404, 348, 349, 350, 351, 352, 331, 70], []⟩,
  ⟨"H2_VALUE_FEATURE_REALIZATION", .openGoal, [12, 327, 329, 330, 331, 332, 334, 404, 408, 400], []⟩,
  ⟨"H2_CALIBRATION", .openGoal, [377, 62, 63, 18, 71, 400, 409, 64, 65, 66], []⟩,
  ⟨"H2_CHART_CYCLE_EXPANSION", .openGoal, [400, 324], []⟩,
  ⟨"H2_FORWARD_CONTRACTION_CALIBRATION", .openGoal, [46, 47, 410, 324, 411], []⟩,
  ⟨"H2_CONE_CALIBRATION", .openGoal, [43, 44, 45, 46, 410, 412, 65, 66, 324, 325, 411], []⟩,
  ⟨"H2_DISCOUNTED_ERROR_CHARGE", .openGoal, [400, 409, 322, 323, 73], []⟩,
  ⟨"H2_SUMMABILITY", .openGoal, [377, 410, 17, 70, 73, 322, 323, 414], []⟩,
  ⟨"H2_VIRTUAL_SECTION4_INTERFACE", .openGoal, [376, 13, 75, 76, 10, 78], []⟩,
  ⟨"H2_VIRTUAL_TAME_FULL_RETURN", .openGoal, [416, 374, 404, 14, 12, 327, 79, 80, 81, 82, 83], []⟩,
  ⟨"VIRTUAL_ROOT_CARRIER_SEPARATION", .openGoal, [375, 137, 138, 139], []⟩,
  ⟨"VIRTUAL_REACHED_CYLINDER_COMPONENT_EXHAUSTION", .openGoal, [175, 305, 306], []⟩,
  ⟨"VIRTUAL_CYLINDER_TARGET_ADDRESS_SELECTOR", .openGoal, [175, 223, 305, 419], []⟩,
  ⟨"VIRTUAL_WAVE_DEMAND_SCHEMA", .openGoal, [149, 150], []⟩,
  ⟨"VIRTUAL_FINITE_WORD_ROOT_PORTRAIT_AUTHORIZATION", .openGoal, [227, 222, 154, 223, 420, 421], []⟩,
  -- Open: whole-trace cofinality exactly on singleton, finite-stage-interior footprints.
  -- Retain ordinary/one-sided sector tracks, full impression equality and separate protection.
  -- Merged PR #156, NOTE.md Section 5 (referee comment 7192034131): actual ambient
  -- q=2,n=1 real 3/9 Misiurewicz all-left address has two distinct prime ends 1/3 and 2/3
  -- with the same impression {alpha}; the universal whole-trace clause is false.
  -- See research/independent_audits/decoration_end_cofinality_20261126/NOTE.md.
  ⟨"DIRECT_DECORATION_END_PRIME_END_COFINALITY", .openGoal, [175], []⟩,
  ⟨"VIRTUAL_END_BLOWUP_REALIZATION", .openGoal, [422, 423, 302, 235, 303], []⟩,
  ⟨"VIRTUAL_DISCONNECTED_MARKING_TRANSFER", .openGoal, [175, 223, 304, 420, 422, 423, 424], []⟩,
  ⟨"VIRTUAL_CANTOR_PACKAGE_REALIZATION", .openGoal, [175, 223, 425], []⟩,
  ⟨"VIRTUAL_PREFIX_LOCAL_SCALE_SELECTOR", .openGoal, [157, 158, 311, 159, 160, 161, 163, 426], []⟩,
  ⟨"VIRTUAL_RETURN_BASE_ATLAS", .openGoal, [156, 157, 158, 427, 313, 220, 138], []⟩,
  ⟨"VIRTUAL_RETURN_BRANCH_LANGUAGE", .openGoal, [152, 310, 311, 428, 421], []⟩,
  ⟨"VIRTUAL_PROVISIONAL_COMPLEMENT_PAIR", .openGoal, [429, 153, 137, 61, 220, 138], []⟩,
  ⟨"VIRTUAL_ACCESS_ACTION_CERTIFICATE", .openGoal, [430, 154, 58, 48, 220], []⟩,
  ⟨"VIRTUAL_WAVE_MARKED_CORRESPONDENCE", .openGoal, [429, 430, 431, 155], []⟩,
  ⟨"VIRTUAL_WAVE_HORIZON_CERTIFICATE", .openGoal, [149, 150, 432], []⟩,
  ⟨"VIRTUAL_UNPROTECTED_ATOM_EXPOSURE", .openGoal, [148, 433, 316], []⟩,
  ⟨"VIRTUAL_AUGMENTED_ATOM_PORT_CERTIFICATE", .openGoal, [148, 433, 434, 316, 315], []⟩,
  ⟨"VIRTUAL_COMMON_FREE_COMPONENT", .openGoal, [148, 221, 315, 435], []⟩,
  ⟨"VIRTUAL_PROTECTED_ROUTING_CERTIFICATE", .openGoal, [148, 418, 220, 221, 436], []⟩,
  ⟨"VIRTUAL_CANONICAL_INTERFACE_CARRIER", .openGoal, [375, 418, 148, 312, 313, 314, 220, 437], []⟩,
  ⟨"VIRTUAL_CORRIDOR_PAIR_NATURALITY", .openGoal, [438, 418, 376, 144, 145], []⟩,
  ⟨"VIRTUAL_ATTACHMENT_RESOLUTION", .openGoal, [438, 375, 376, 418, 146, 147, 144, 145], []⟩,
  ⟨"VIRTUAL_BOUNDED_ATTACHMENT_SUPPORT", .openGoal, [376, 58, 136, 139, 15, 143, 144, 145, 147, 439, 440], []⟩,
  ⟨"H2_VIRTUAL_LONG_ITERATE_WAVE", .openGoal, [416, 376, 374, 132, 131, 56, 58, 86, 87, 134, 135, 136, 137, 138, 418, 139, 140, 141, 142, 143, 441, 133], []⟩,
  ⟨"H2_ENTROPY_DICHOTOMY", .openGoal, [377, 415, 416, 417, 442, 77, 404, 408, 68], []⟩,
  ⟨"MBTT", .openGoal, [377, 410, 412, 413, 415, 443], []⟩,
  ⟨"H3_COERCIVITY", .openGoal, [377, 444, 39, 371], []⟩,
  -- PR #288 referee: route dead, obligation remains open. Ordinary two-step
  -- Thurston pullback cannot descend through literal even-mark forgetting and
  -- renormalization without extra marking data at quadratic centers of period 2m ≥ 6.
  -- See ThurstonEvenForgetting.no_factor_on_open_marked_chart and the merged note.
  -- PR #292 referee: route dead; obligation remains open. For every quadratic center of
  -- exact critical period 2m ≥ 6, let sigma be ordinary local Thurston pullback in the full
  -- marked moduli chart normalized at the critical point, critical value and infinity, and
  -- let F(x)=(x_{2j}/x_2)_{0 ≤ j < m}. For any open neighborhood U of the center marking on
  -- which the local branch is defined, any set S and any functions E:U→S, D:S→C^m, H:S→S
  -- satisfying D(E(x))=F(x) on U and E(sigma^2 x)=H(E(x)) whenever x,sigma^2 x are in U,
  -- there is an open neighborhood V contained in U of the center marking on which E is
  -- injective on the full finite marking. The period-halving rigidity route via a genuinely
  -- lossy deterministic augmentation preserving this normalized even-mark readout is dead,
  -- including retention of the normalization scale alone; no other route or ledger status
  -- is changed.
  -- Evidence: ThurstonLosslessFactor.retained_word_recovers_full_marking;
  -- ThurstonLosslessFactor.equal_factor_states_force_same_marking;
  -- contributions/h4_thurston_lossless_factor_20261128/NOTE.md.
  -- Referee: https://github.com/dovvnloading/loops-research-archive/pull/292#issuecomment-7248550509
  -- PR #296 referee: route dead; obligation remains open. For every integer stride r ≥ 3 and
  -- integer m > 2^(r-1), at every quadratic center of f_c(z)=z^2+c of exact critical period
  -- rm, let sigma be the ordinary local Thurston pullback on the full marked moduli chart
  -- normalized at the critical point, critical value and infinity, and let
  -- F_r(x)=(x_{rj}/x_r)_{0 ≤ j < m}. For any open neighborhood U of the center marking on
  -- which sigma^r is defined, any set S, and any functions E:U→S, D:S→C^m, H:S→S satisfying
  -- D(E(x))=F_r(x) on U and E(sigma^r x)=H(E(x)) whenever x,sigma^r x are in U, there exists
  -- an open neighborhood V contained in U of the center marking on which E is injective on the
  -- full finite marking. The higher-stride rigidity route via a genuinely locally lossy
  -- deterministic factor of ordinary r-fold pullback preserving this normalized cyclic stride
  -- readout is dead in that range. The stride-two case was already recorded in #292; no other
  -- route or ledger status is changed.
  -- Evidence: ThurstonStride.blockPoly_scaled_rigidity; ThurstonStride.stride_polynomial_identity;
  -- ThurstonStride.stride_recovers_coefficients; ThurstonStride.stride_word_recovers_marking;
  -- ThurstonStride.stride_factor_lossless; ThurstonStride.actual_center_cycle;
  -- contributions/h4_thurston_stride_rigidity_20261128/NOTE.md.
  -- The finite cover results and center normalization are Lean-checked; the local ordinary
  -- Thurston chart identification and neighborhood shrinking are written mathematics.
  -- Referee: https://github.com/dovvnloading/loops-research-archive/pull/296#issuecomment-7249439868
  ⟨"H4_RIGIDITY", .openGoal, [445], []⟩,
  ⟨"CONDITIONAL_REDUCTION", .ledgerProved, [0, 39], [377, 444, 445, 446]⟩,
  ⟨"UNIVERSAL_PROTECTED_TOWER_CLOSURE", .openGoal, [377, 444, 445, 446], []⟩,
  ⟨"UPTCR_IMPLIES_MLC", .ledgerProved, [0, 39], [448]⟩,
  ⟨"UPTCR_CROSS_VALIDATION", .ledgerProved, [39, 87, 313, 314], [448]⟩,
  ⟨"TERMINAL_NONLC_HUBBARD_CARRIER_PROPER", .openGoal, [21, 165], []⟩,
  ⟨"KKL_STATIONARY_MARKED_FIXED_END_PAIR_CERTIFICATE", .openGoal, [196, 197, 190], []⟩,
  ⟨"KKL_STATIONARY_TYPED_PAIRED_WAVE_REALIZATION", .openGoal, [197, 116, 191, 190], []⟩,
  ⟨"KKL_STATIONARY_BL0_UNIFORM_SURVIVOR_RESPONSE", .openGoal, [195, 453, 194], []⟩,
  ⟨"KKL_STATIONARY_SURVIVOR_EXCLUSION_OR_CHARGE", .openGoal, [198, 199, 454], []⟩,
  ⟨"KKL_STATIONARY_UNIFORM_COLLAR_EXIT_CHARGE", .openGoal, [200, 201], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_PHYSICAL_ROOT", .ledgerProved, [99, 98], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION", .ledgerProved, [457], [100, 101]⟩,
  ⟨"KKL_STATIONARY_SELECTED_PREDECESSOR_TERMINAL_VERTEX_SATURATION", .openGoal, [102, 21, 99, 107, 109], []⟩,
  ⟨"KKL_STATIONARY_PREDECESSOR_ENDPOINT_GATE_COHERENCE", .openGoal, [99, 103, 104, 100, 101], []⟩,
  ⟨"DIRECT_DECORATION_TILE_CENTRAL_OVERLAP_REFLECTION", .openGoal, [20], []⟩,
  ⟨"DIRECT_DECORATION_DEGREE_ONE_PSEUDO_EMBEDDING", .openGoal, [20, 273, 279, 274], []⟩,
  ⟨"ESCAPE_RETURN_KL_PSEUDOPIECE_CONFORMAL_IDEAL_BOUNDARY", .openGoal, [177, 159], []⟩,
  ⟨"VIRTUAL_VERTEX_PACKAGE_SELECTOR", .openGoal, [162, 163, 161, 426, 433, 309], []⟩,
  ⟨"VIRTUAL_SCALE_TO_PUZZLE_SELECTOR", .openGoal, [427, 433, 309, 464], []⟩,
  ⟨"VIRTUAL_ATTACHMENT_FREE_ANCHOR", .openGoal, [438, 375, 376, 418, 146, 147], []⟩,
  ⟨"MLC", .openGoal, [0, 377, 444, 445, 446, 447], []⟩,
  ⟨"SCHLEICHER_RATIONAL_PARAMETER_RAY_LANDING", .sourceImported, [], []⟩,
  ⟨"MILNOR_RATIONAL_DYNAMICAL_RAY_LANDING", .sourceImported, [], []⟩,
  ⟨"MILNOR_BOTTCHER_CONNECTED_POLYNOMIAL", .sourceImported, [], []⟩,
  ⟨"DOUADY_HUBBARD_TUNING_EMBEDDING", .sourceImported, [], []⟩,
  ⟨"DOUADY_TUNING_BINARY_ANGLE_SUBSTITUTION", .sourceImported, [], []⟩,
  ⟨"MILNOR_ORBIT_PORTRAIT_WAKE", .sourceImported, [], []⟩,
  ⟨"CURGUS_MASCIONI_ROOT_MULTISET_CONTINUITY", .sourceImported, [], []⟩,
  ⟨"MUNKRES_TYCHONOFF_PRODUCT_COMPACTNESS", .sourceImported, [], []⟩,
  ⟨"RUDIN_ARZELA_ASCOLI", .sourceImported, [], []⟩,
  ⟨"RUDIN_HOLOMORPHIC_LOCALLY_UNIFORM_LIMIT", .sourceImported, [], []⟩,
  ⟨"RUDIN_HOLOMORPHIC_OPEN_MAPPING", .sourceImported, [], []⟩
]

def countWith (s : Status) : Nat :=
  (claims.toList.filter (fun c => c.status == s)).length

def dependencyCount : Nat :=
  claims.toList.foldl (fun total c => total + c.deps.length) 0

def assumptionCount : Nat :=
  claims.toList.foldl (fun total c => total + c.assumptions.length) 0

/-- Including assumption edges is essential: e.g. the recorded
    conditional UPTCR=>MLC statement has an open premise. -/
def edgesPointBackward : Bool :=
  (List.range claims.size).all (fun i =>
    (claims[i]!).deps.all (fun d => d < i) &&
    (claims[i]!).assumptions.all (fun d => d < i))

/-- The 318 documentary proved nodes have no direct *ordinary*
    dependency on a node labeled open. Conditional hypotheses are
    separate, and need NOT be discharged. -/
def ordinaryProofDependenciesClosed : Bool :=
  (List.range claims.size).all (fun i =>
    let c := claims[i]!
    c.status != .ledgerProved ||
      c.deps.all (fun d => (claims[d]!).status != .openGoal))

def conditionalPaperProofCount : Nat :=
  (claims.toList.filter (fun c =>
    c.status == .ledgerProved && !c.assumptions.isEmpty)).length

/-- Open goals whose ordinary prerequisites are already documentary
    proved/imported. This is a queue, NOT an analytic-proveability test. -/
def unblockedOpenCount : Nat :=
  (claims.toList.filter (fun c =>
    c.status == .openGoal &&
      c.deps.all (fun d => (claims[d]!).status != .openGoal))).length

theorem exact_ledger_size : claims.size = 479 := by decide +kernel
theorem imported_count : countWith .sourceImported = 45 := by decide +kernel
theorem documentary_proved_count : countWith .ledgerProved = 318 := by decide +kernel
theorem open_count : countWith .openGoal = 116 := by decide +kernel
theorem recorded_dependency_count : dependencyCount = 1042 := by decide +kernel
theorem recorded_conditional_count : conditionalPaperProofCount = 15 := by decide +kernel
theorem open_frontier_count : unblockedOpenCount = 21 := by decide +kernel
theorem acyclic_including_hypotheses : edgesPointBackward = true := by decide +kernel
theorem documentary_proved_deps_not_open :
    ordinaryProofDependenciesClosed = true := by decide +kernel

/-- The main research gates remain OPEN in the canonical ledger. -/
theorem terminal_research_gates_remain_open :
    ((claims[377]!).id = "H1_MARKED_CONSTRUCTION" ∧
     (claims[377]!).status = .openGoal) ∧
    ((claims[410]!).id = "H2_CALIBRATION" ∧
     (claims[410]!).status = .openGoal) ∧
    ((claims[445]!).id = "H3_COERCIVITY" ∧
     (claims[445]!).status = .openGoal) ∧
    ((claims[446]!).id = "H4_RIGIDITY" ∧
     (claims[446]!).status = .openGoal) ∧
    ((claims[448]!).id = "UNIVERSAL_PROTECTED_TOWER_CLOSURE" ∧
     (claims[448]!).status = .openGoal) ∧
    ((claims[467]!).id = "MLC" ∧
     (claims[467]!).status = .openGoal) := by
  decide +kernel

/-- The conditional implication is recorded as documentary proved,
    but its single hypothesis is the still-open universal package. -/
theorem terminal_conditional_hypothesis_is_explicit :
    (claims[449]!).id = "UPTCR_IMPLIES_MLC" ∧
    (claims[449]!).status = .ledgerProved ∧
    (claims[449]!).assumptions =
      [448] := by
  decide +kernel

#print axioms exact_ledger_size
#print axioms acyclic_including_hypotheses
#print axioms terminal_research_gates_remain_open
#print axioms terminal_conditional_hypothesis_is_explicit

end LoopsFormal.ResearchLedger
