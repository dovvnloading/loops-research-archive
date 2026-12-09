import Std

/-!
# Source-ledger dependency and conditional-hypothesis audit

Generated from the canonical `ledger.json` source lock.
Run `python code/verify_lean_frontier_sync.py` after any ledger edit.

This encodes the status *reported by the research ledger*, NOT a proof of
the 484 mathematical statements. In particular, `.ledgerProved` is a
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
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT_MISSED_CONTACT", .openGoal, [99, 98], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT_DISCONNECTED_ROOT_ONLY", .ledgerProved, [99, 98], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_DEPTH_H_COMPLEMENT", .openGoal, [99, 98], []⟩,
  ⟨"FINITE_MARKED_TREE_TERMINAL_PRUNING", .ledgerProved, [], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_ALPHA_PREDECESSOR_CHAIN", .ledgerProved, [97], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_ENDPOINT_CYCLE_AVOIDANCE", .ledgerProved, [33, 104], []⟩,
  ⟨"KKL_STATIONARY_TERMINAL_CRITICAL_LIMB_INVERSE_SHEETS", .ledgerProved, [33, 97, 104], []⟩,
  ⟨"PERIODICALLY_REPELLING_PQL_FILLED_JULIA_EMPTY_INTERIOR", .ledgerProved, [22, 23], []⟩,
  ⟨"KKL_STATIONARY_LC_TERMINAL_SHEET_MCI", .ledgerProved, [103, 21, 99, 105, 106, 107], []⟩,
  ⟨"KKL_STATIONARY_MODEL_TERMINAL_SHEET_INCIDENCE", .ledgerProved, [103, 21, 106], []⟩,
  ⟨"KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT", .openGoal, [21, 109, 99], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE", .openGoal, [99, 21, 108, 109, 110], []⟩,
  ⟨"KKL_STATIONARY_CRITICAL_LIMB_ORBIT_DISTINCTNESS", .ledgerProved, [21, 33], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_PREDECESSOR_CONTINUUM_SATURATION", .ledgerProved, [21, 33, 99], []⟩,
  ⟨"KKL_STATIONARY_LINE1598_TREE_DISJOINTNESS_REDUCTION", .ledgerProved, [112, 113, 99], [111]⟩,
  ⟨"KKL_STATIONARY_INCOMING_WINDOW_ANCHOR", .openGoal, [96, 99, 100, 101, 102, 111, 114], []⟩,
  ⟨"PQL_STRICT_SYNCHRONIZED_CHAIN_RECONSTRUCTION", .ledgerProved, [], []⟩,
  ⟨"PQL_SEGMENTED_OCCURRENCE_RECONSTRUCTION", .ledgerProved, [116], []⟩,
  ⟨"PQL_ITERATE_FILLED_GRAPH_NATURALITY", .ledgerProved, [23], []⟩,
  ⟨"KKL_STATIONARY_FINITE_EMBEDDED_COLLAR_NATURALITY", .ledgerProved, [118], []⟩,
  ⟨"KKL_STATIONARY_TWO_OCCURRENCE_BINDER", .openGoal, [115, 92, 117, 119], []⟩,
  ⟨"KKL_STATIONARY_RETAINED_PORTION_REALIZATION", .openGoal, [120], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_SEPARATOR_REALIZATION", .openGoal, [21, 98, 104, 106], []⟩,
  ⟨"KKL_STATIONARY_MARKED_ACCESS_ITINERARY", .openGoal, [118, 98, 122], []⟩,
  ⟨"KKL_STATIONARY_FINAL_COMPONENT_REALIZATION", .ledgerProved, [118, 55, 98], []⟩,
  ⟨"KKL_STATIONARY_DEGREE_TWO_CORRECTION", .ledgerProved, [124], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_CORRIDOR_CONFINEMENT", .openGoal, [121, 123, 125], []⟩,
  ⟨"KKL_STATIONARY_SELECTED_COLLAR_DECK_NONCOLLISION", .openGoal, [123, 126, 125], []⟩,
  ⟨"KKL_STATIONARY_TWO_SIDED_WAVE_NONCOLLISION", .openGoal, [121, 123, 126, 127, 125], []⟩,
  ⟨"KKL_STATIONARY_POINTWISE_TWO_PATH_BREAK", .openGoal, [128], []⟩,
  ⟨"KKL_STATIONARY_FINAL_FIXED_COMPONENT_EXIT", .openGoal, [124, 123, 129], []⟩,
  ⟨"KKL_STATIONARY_TYPED_BOUNDED_DEGREE_PUSHFORWARD", .openGoal, [130, 125, 30], []⟩,
  ⟨"KKL_PARABOLIC_WAVE_STATIONARY_PROOF_REPAIR", .openGoal, [95, 129, 130, 131], []⟩,
  ⟨"KKL_PARABOLIC_WAVE_AMPLIFICATION", .openGoal, [85, 132], []⟩,
  ⟨"FINITE_HORIZON_KKL_WAVE_REDUCTION", .ledgerProved, [56, 57, 58, 86, 87], [133]⟩,
  ⟨"FINITE_INVERSE_TREE_FAN_SATURATION", .ledgerProved, [53, 79], []⟩,
  ⟨"FORWARD_HULL_COMPONENT_NO_GO", .ledgerProved, [], []⟩,
  ⟨"SATURATED_SEED_FOREST", .ledgerProved, [50, 53], []⟩,
  ⟨"ROOT_PULLBACK_FOREST_EQUIVALENCE", .ledgerProved, [137, 53], []⟩,
  ⟨"CRITICAL_VALUE_CORRIDOR_CRITERION", .ledgerProved, [138, 53], []⟩,
  ⟨"FINITE_OBSTACLE_FORWARD_CLOSURE", .ledgerProved, [137, 57], []⟩,
  ⟨"FINITE_FAN_RIBBON_PULLBACK", .ledgerProved, [137, 135], []⟩,
  ⟨"ENDPOINT_BIRTH_ACCOUNTING", .ledgerProved, [141], []⟩,
  ⟨"LOCAL_CARRIER_EQUALITY_NO_BIRTH", .ledgerProved, [141, 142], []⟩,
  ⟨"ATTACHMENT_SUPPORT_REDUCTION", .ledgerProved, [15, 142, 143], []⟩,
  ⟨"CORRIDOR_ATTACHMENT_TRANSPORT", .ledgerProved, [139, 144], []⟩,
  ⟨"UNIVALENT_CARRIER_PAIR_TRANSPORT", .ledgerProved, [139, 145], []⟩,
  ⟨"ATTACHMENT_FREE_ANCHOR_UNDERDETERMINATION", .ledgerProved, [], []⟩,
  ⟨"FINITE_ATTACHMENT_ORBIT_CLOSURE", .ledgerProved, [144, 145], []⟩,
  ⟨"INTERFACE_PROOF_USE_INVENTORY", .ledgerProved, [], []⟩,
  ⟨"HORIZON_FIRST_INVENTORY_AUDIT", .ledgerProved, [149], []⟩,
  ⟨"RESOLVED_FINITE_WAVE_HORIZON_COMPILER", .ledgerProved, [150], []⟩,
  ⟨"KKL_NATIVE_WAVE_HORIZON_CONTROL", .ledgerProved, [151], [85]⟩,
  ⟨"RETURN_PATH_LANGUAGE", .ledgerProved, [], []⟩,
  ⟨"FORWARD_COHERENT_COMPLEMENT_PAIR", .ledgerProved, [49, 57], []⟩,
  ⟨"PRIME_END_MARKING_ACTION_CRITERION", .ledgerProved, [48], []⟩,
  ⟨"MARKED_PAIR_ENLARGEMENT_NATURALITY", .ledgerProved, [155], []⟩,
  ⟨"RETURN_BASE_UNDERDETERMINATION", .ledgerProved, [], []⟩,
  ⟨"NATIVE_PRINCIPAL_NEST_RETURN_ATLAS", .ledgerProved, [19, 48], []⟩,
  ⟨"ISOTOPY_CLASS_RETURN_UNDERDETERMINATION", .ledgerProved, [], []⟩,
  ⟨"FIRST_DECORATION_SCALE_ESCAPE_ATLAS", .ledgerProved, [20, 48], []⟩,
  ⟨"CRITICAL_BASE_CYCLE_EXCLUSION", .ledgerProved, [20, 160], []⟩,
  ⟨"DECORATION_FAN_GROWTH", .ledgerProved, [20], []⟩,
  ⟨"NATIVE_HUBBARD_SUBTREE_FUNCTORIALITY", .ledgerProved, [21], []⟩,
  ⟨"TERMINAL_CYCLE_HUBBARD_ANCHOR", .ledgerProved, [21, 163, 161], []⟩,
  ⟨"TERMINAL_NATIVE_HUBBARD_CARRIER_FULLNESS", .ledgerProved, [164, 107], []⟩,
  ⟨"TERMINAL_LC_NATIVE_HUBBARD_CARRIER_PROPER", .ledgerProved, [21, 164], []⟩,
  ⟨"TERMINAL_RELATIVE_COVER_SUBGROUP_ALIGNMENT", .ledgerProved, [165, 20], []⟩,
  ⟨"TERMINAL_K1_EXTERIOR_PUZZLE_VERTEX_CANDIDATE_SET", .ledgerProved, [161, 20], []⟩,
  ⟨"TERMINAL_K1_TO_K0_PATH_PUZZLE_VERTEX_CANDIDATES", .ledgerProved, [168, 164], []⟩,
  ⟨"PUZZLE_VERTEX_EXTERIOR_COMPONENT_INJECTIVITY", .ledgerProved, [20], []⟩,
  ⟨"TERMINAL_K1_UNIQUE_PUZZLE_VERTEX_ANCHOR", .ledgerProved, [168, 169, 170], []⟩,
  ⟨"KL_TILE_INTERIOR_HOMOGENEOUS_TRACE", .ledgerProved, [20], []⟩,
  ⟨"TERMINAL_ANCHOR_COMPACT_HALF_COLLARS", .ledgerProved, [171, 172], []⟩,
  ⟨"TERMINAL_PROPER_ACCESS_CHANNEL_ATLAS", .ledgerProved, [167, 173], []⟩,
  ⟨"KL_PSEUDOPIECE_CONFORMAL_IDEAL_BOUNDARY", .ledgerProved, [20], []⟩,
  ⟨"DIRECT_DECORATION_PULLBACK_COMPACTIFICATION", .ledgerProved, [20, 160, 161], []⟩,
  ⟨"DIRECT_DECORATION_BIGRADED_KL_STAGE_GRID", .ledgerProved, [160, 176, 175], []⟩,
  ⟨"FINITE_GRID_AND_TERMINAL_KL_PSEUDOPIECE_CONFORMAL_IDEAL_BOUNDARY", .ledgerProved, [175, 177, 161], []⟩,
  ⟨"TERMINAL_LOCAL_CHANNEL_TO_KL_WELDING", .ledgerProved, [167, 174, 178], []⟩,
  ⟨"TERMINAL_KL_FINITE_SIDE_REFINEMENT", .ledgerProved, [179, 178], []⟩,
  ⟨"TERMINAL_FINAL_ROOT_COVER_OBSTACLE_DECOMPOSITION", .ledgerProved, [165, 167], []⟩,
  ⟨"TERMINAL_CERTIFIED_CHANNEL_FINAL_ROOT_STABILITY", .ledgerProved, [174, 179, 181], []⟩,
  ⟨"TERMINAL_OUTER_SEAM_DECK_NORMALIZATION", .ledgerProved, [167, 20], []⟩,
  ⟨"TERMINAL_SEAM_LIFT_END_PROPERNESS", .ledgerProved, [183, 167], []⟩,
  ⟨"TERMINAL_KL_FINITE_ENDPOINT_FIVE_WAY_CLASSIFICATION", .ledgerProved, [184, 178], []⟩,
  ⟨"DENSE_ONE_GATE_HAIR_ACCESS_NO_GO", .ledgerProved, [16], []⟩,
  ⟨"TERMINAL_ACCESS_SURVIVAL_EQUIVALENCE", .ledgerProved, [167, 173, 174, 180, 182], []⟩,
  ⟨"TERMINAL_FORWARD_INVARIANT_CARRIER_DENSE_OBSTACLE_NO_GO", .ledgerProved, [26, 23, 107, 187, 166], []⟩,
  ⟨"TERMINAL_KL_ORDERED_MULTICURVE_OVERFLOW", .ledgerProved, [], []⟩,
  ⟨"TERMINAL_KL_SUBMULTICURVE_OVERFLOW_TRANSFER", .ledgerProved, [20, 189], []⟩,
  ⟨"KKL_FIXED_END_ACCESS_TYPE_OBSTRUCTION", .ledgerProved, [27], []⟩,
  ⟨"KKL_ACCESS_SEEDED_MAXIMAL_LIFT_MEASURABILITY", .ledgerProved, [], []⟩,
  ⟨"KKL_BROAD_WAVE_PUSHFORWARD_COUNTEREXAMPLE", .ledgerProved, [28], []⟩,
  ⟨"KKL_STATIONARY_EXACT_OCCURRENCE_SERIES_CONDUCTANCE", .ledgerProved, [28], []⟩,
  ⟨"KKL_WAVE_PUSHFORWARD_UNIFORM_PACKET_CONSTANT", .openGoal, [29, 193], []⟩,
  ⟨"KKL_STATIONARY_CONDITIONAL_PAIRED_WAVE_RESPONSE_ALGEBRA", .ledgerProved, [194], [195]⟩,
  ⟨"KKL_FIXED_END_WAD_SPLIT_FINITE_SELECTOR", .ledgerProved, [27], []⟩,
  ⟨"KKL_STATIONARY_SURVIVOR_PARTITION_AND_POINTWISE_SWITCH", .ledgerProved, [92, 117], []⟩,
  ⟨"KKL_STATIONARY_ABSTRACT_FINITE_ROUTE_EXIT_SCHEMA", .ledgerProved, [198, 189], []⟩,
  ⟨"KKL_STATIONARY_CONDITIONAL_VERTICAL_PACKET_CHARGE", .ledgerProved, [198], []⟩,
  ⟨"KKL_STATIONARY_COLLAR_EXIT_OVERFLOW", .ledgerProved, [119, 189], []⟩,
  ⟨"KAHN_QUALITATIVE_COLLAR_VERTICAL_CHARGE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"KKL_STATIONARY_QUANTITATIVE_DEFECT_BOUND", .openGoal, [117, 201, 125], []⟩,
  ⟨"KKL_STATIONARY_QSDB_SUFFICIENCY", .ledgerProved, [125], [203]⟩,
  ⟨"KKL_STATIONARY_MONOTONE_FULL_LIFT_IDENTIFICATION", .openGoal, [21, 104, 98], []⟩,
  ⟨"KKL_STATIONARY_MONOTONE_FULL_LIFT_IMPLIES_MCI", .ledgerProved, [109, 106], [205]⟩,
  ⟨"KKL_STATIONARY_SMALL_JULIA_POINT_COLLAPSE_OBSTRUCTION", .ledgerProved, [21, 23, 107, 24, 25], []⟩,
  ⟨"KKL_STATIONARY_LC_LINE1598_REPAIR", .ledgerProved, [108, 114], []⟩,
  ⟨"KKL_STATIONARY_OFF_BY_ONE_PASS_THROUGH_REDUCTION", .ledgerProved, [], [129]⟩,
  ⟨"PQL_RAW_UNTAGGED_PATH_IMAGE_COLLISION", .ledgerProved, [], []⟩,
  ⟨"PQL_WAVE_TO_WAVE_UNTAGGED_PATH_IMAGE_COLLISION", .ledgerProved, [210], []⟩,
  ⟨"TERMINAL_WAVE_CREST_TO_KL_WIDTH_CONDITIONAL", .ledgerProved, [189, 20], []⟩,
  ⟨"FINITE_EXACT_CANTOR_ENCODING_OBSTRUCTION", .ledgerProved, [], []⟩,
  ⟨"FINITE_QUOTIENT_OBSERVABILITY_CRITERION", .ledgerProved, [], []⟩,
  ⟨"NESTED_FULL_PACKET_NONSEPARATION", .ledgerProved, [16], []⟩,
  ⟨"DIRECT_DECORATION_FULL_FIBERS", .ledgerProved, [176], []⟩,
  ⟨"DIRECT_DECORATION_GLOBAL_NONSEPARATION", .ledgerProved, [216, 215], []⟩,
  ⟨"DIRECT_DECORATION_GAP_CELL_ATLAS", .ledgerProved, [176], []⟩,
  ⟨"DIRECT_DECORATION_FINITE_PACKET_REPLACEMENT", .ledgerProved, [217, 218, 215], []⟩,
  ⟨"PROPER_PROTECTED_IMPRESSION_EXPOSURE", .ledgerProved, [], []⟩,
  ⟨"PROTECTED_REGULATED_CONNECTOR_REALIZATION", .ledgerProved, [], []⟩,
  ⟨"PROTECTED_FREE_COMPONENT_CRITERION", .ledgerProved, [221], []⟩,
  ⟨"DIRECT_DECORATION_FINITE_PROTECTED_CARRIER", .ledgerProved, [219, 220, 222, 221], []⟩,
  ⟨"PULLBACK_GAP_ENLARGEMENT_NATURALITY", .ledgerProved, [176], []⟩,
  ⟨"CRITICAL_CUT_POINTWISE_CONSERVATION", .ledgerProved, [], []⟩,
  ⟨"PROPER_COMMUTING_SQUARE_DEGREE_LAW", .ledgerProved, [], []⟩,
  ⟨"LOCAL_OFF_CRITICAL_CYLINDER_SQUARE", .ledgerProved, [], []⟩,
  ⟨"RETIMED_FINITE_CYLINDER_PAIR", .ledgerProved, [176], []⟩,
  ⟨"CRITICALITY_LOCATION_SWAP_NO_GO", .ledgerProved, [], []⟩,
  ⟨"CRITICAL_TIME_SHEAR_NO_GO", .ledgerProved, [], []⟩,
  ⟨"STAGEWISE_CRITICAL_WORD_LADDER", .ledgerProved, [226], []⟩,
  ⟨"QUADRATIC_JORDAN_BASE_CHANGE_DICHOTOMY", .ledgerProved, [], []⟩,
  ⟨"PLANAR_CRITICAL_SPINE_TELESCOPE_COMPILER", .ledgerProved, [232], []⟩,
  ⟨"FINITE_PLANAR_TELESCOPE_IDENTITY", .ledgerProved, [233, 225], []⟩,
  ⟨"PLANAR_END_COLLAPSE_NO_GO", .ledgerProved, [176], []⟩,
  ⟨"NORMALIZED_RETIMED_GERM_CONSTANCY", .ledgerProved, [228], []⟩,
  ⟨"NORMALIZED_END_DIRECT_LIMIT", .ledgerProved, [236], []⟩,
  ⟨"DEPTH_GRADED_CYLINDER_MATERIALIZATION", .ledgerProved, [228], []⟩,
  ⟨"FINITE_ELECTRODE_RESPONSE", .ledgerProved, [], []⟩,
  ⟨"END_CHART_OBSERVABLE_INVARIANCE", .ledgerProved, [237, 239], []⟩,
  ⟨"SERIAL_EXHAUSTION_RESISTANCE_BOUND", .ledgerProved, [], []⟩,
  ⟨"SCALAR_NECK_TRACE_MODE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"FULL_TRACE_RECTANGLE_DTN", .ledgerProved, [], []⟩,
  ⟨"TRACE_RESPONSE_SEMIGROUP", .ledgerProved, [243], []⟩,
  ⟨"EQUIPOTENTIAL_COLLAPSE_CRITERION", .ledgerProved, [243], []⟩,
  ⟨"SHORTED_EQUIPOTENTIAL_NODAL_RESPONSE", .ledgerProved, [245, 244], []⟩,
  ⟨"TRACE_RENORMALIZED_NECK_ESTIMATE", .ledgerProved, [243], []⟩,
  ⟨"END_TRACE_RESPONSE_COMPACTIFICATION", .ledgerProved, [247], []⟩,
  ⟨"HILBERT_TRACE_GLUE_CALCULUS", .ledgerProved, [], []⟩,
  ⟨"TRACE_STABLE_STRICT_TRANSITION_TRANSFER", .ledgerProved, [247, 249], []⟩,
  ⟨"PULLED_EQUIPOTENTIAL_SERIAL_RECTANGLE_NO_GO", .ledgerProved, [176], []⟩,
  ⟨"ACTIVE_INACTIVE_PHYSICAL_CELL", .ledgerProved, [], []⟩,
  ⟨"ATTACHMENT_ARC_OPEN_ATOM_REFINEMENT", .ledgerProved, [], []⟩,
  ⟨"REGULAR_INTERFACE_FIBER_PRODUCT_RESPONSE", .ledgerProved, [], []⟩,
  ⟨"FINITE_TAME_CONTACT_OVERLAY_RESPONSE", .ledgerProved, [254], []⟩,
  ⟨"INFIMUM_PUSHFORWARD_FUNCTORIALITY", .ledgerProved, [], []⟩,
  ⟨"CLOSED_FORM_PUSHFORWARD_NO_GO", .ledgerProved, [256], []⟩,
  ⟨"FIXED_STANDARD_NECK_MULTIPORT_COMPACTIFICATION", .ledgerProved, [247, 249], []⟩,
  ⟨"QUADRATIC_PRIMITIVE_ROOT_PARABOLIC_NONDEGENERACY", .ledgerProved, [3], []⟩,
  ⟨"FIXED_MODULUS_AMBIENT_END_NO_GO", .ledgerProved, [], []⟩,
  ⟨"SERIAL_ANNULUS_SINGLETON_BRIDGE", .ledgerProved, [], []⟩,
  ⟨"MULTIPORT_TRACE_GAUGE_AND_STRICTNESS_NO_GO", .ledgerProved, [243], []⟩,
  ⟨"WOT_WELDING_ALGEBRA_NO_GO", .ledgerProved, [], []⟩,
  ⟨"DYADIC_BOTTCHER_EXTERNAL_TRACE_ISOMETRY", .ledgerProved, [176], []⟩,
  ⟨"BINARY_DIRECT_DECORATION_NESTED_SEPARATOR_CALCULUS", .ledgerProved, [176, 254, 255], []⟩,
  ⟨"FIXED_BLOCK_BINARY_CONTACT_AUTOMATON", .ledgerProved, [20, 176, 265], []⟩,
  ⟨"FIXED_KKL_PAIR_STATE_MOMENT_FACTORIZATION", .ledgerProved, [12, 34], []⟩,
  ⟨"FINITE_LINEAR_LABEL_MARKING_ENUMERATOR", .ledgerProved, [], []⟩,
  ⟨"PULL_PUSH_WELDING_WORD_COMPOSITION_NO_GO", .ledgerProved, [], []⟩,
  ⟨"DEGREE_ONE_ANNULUS_IMMERSION_INJECTIVITY_NO_GO", .ledgerProved, [], []⟩,
  ⟨"KAHN_ANNULUS_GLOBAL_INJECTIVITY_NO_GO", .ledgerProved, [], []⟩,
  ⟨"PSI_QL_GLOBAL_INJECTIVITY_NO_GO", .ledgerProved, [], []⟩,
  ⟨"KL_LOCALIZATION_SUBGROUP_REFLECTION_CRITERION", .ledgerProved, [20], []⟩,
  ⟨"KL_TILE_INJECTIVITY_BASE_ANNULUS_REDUCTION", .ledgerProved, [20], []⟩,
  ⟨"KL_CANONICAL_LOCALIZATION_FORCED_COLLISION", .ledgerProved, [273, 274], []⟩,
  ⟨"KL_LOCALIZATION_SHEET_RESOLUTION_FACTORIZATION", .ledgerProved, [273, 275], []⟩,
  ⟨"KAHN_ITERATE_COMPLEMENTARY_COMPONENT_ALIGNMENT", .ledgerProved, [275, 276], []⟩,
  ⟨"RESOLVED_INTERMEDIATE_RELATIVE_IDEAL_BOUNDARY", .ledgerProved, [276, 277], []⟩,
  ⟨"CANONICAL_KL_WHOLE_TILE_CORRESPONDENCE_NO_GO", .ledgerProved, [276, 175, 278], []⟩,
  ⟨"TILE_INJECTIVITY_GLUE_EMBEDDING_CRITERION", .ledgerProved, [20], []⟩,
  ⟨"EMBEDDED_DISK_ACCESSIBLE_FOOTPRINT_THEOREM", .ledgerProved, [15], []⟩,
  ⟨"FINITE_HORIZON_KAHN_COLLAR_EMBEDDING", .ledgerProved, [20, 274, 280, 281], []⟩,
  ⟨"CANONICAL_KL_RESTRICTED_INTERFACE_CLASSIFICATION", .ledgerProved, [276, 277, 278, 279, 282], []⟩,
  ⟨"FULL_KL_PSEUDOPIECE_MAXIMAL_LIFT_PROPERNESS", .ledgerProved, [283, 175, 15], []⟩,
  ⟨"PARAMETRIZED_PULLBACK_KKL_EXHAUSTION_NO_GO", .ledgerProved, [283, 284, 15], []⟩,
  ⟨"FINITE_BINDER_PROOF_USE_LEDGER_COMPILER", .ledgerProved, [149, 285], []⟩,
  ⟨"KKL_BOUNDED_VISITS_ARITHMETIC_AFTER_GROWTH", .ledgerProved, [], [85]⟩,
  -- PR #287 referee: route dead, obligation remains open. The two exact archived
  -- occurrence ownership obstructions are no_total_endpoint_boundary_selector and
  -- no_label_factored_source_selector in KKLSourceOccurrenceCover.lean.
  ⟨"KKL_NATIVE_WAVE_WANDERERS_QUERY_SCHEMA_BOUNDARY_MAP", .openGoal, [286, 84, 15, 285], []⟩,
  ⟨"KKL_WANDERERS_THEOREM_COMPLETE_REPAIR", .openGoal, [288], []⟩,
  ⟨"KKL_LOCALIZED_WANDERERS_ROUTE_REALIZATION_CERTIFICATE", .openGoal, [288], []⟩,
  ⟨"KKL_LOCALIZED_WANDERERS_APPLICATION_REDUCTION", .ledgerProved, [84], [289, 290]⟩,
  ⟨"ONE_DIMENSIONAL_CYLINDER_STAGE_COLLAPSE_NO_GO", .ledgerProved, [177], []⟩,
  ⟨"DIRECT_DECORATION_COMPONENT_ADDRESS_FINITE_PHASE_SKELETON", .ledgerProved, [176, 177], []⟩,
  ⟨"CARRIER_ACCESS_TO_KL_MULTICURVE_BRIDGE", .ledgerProved, [177, 178], []⟩,
  ⟨"TERMINAL_ANCHOR_NOT_SMALL_JULIA_VERTEX", .ledgerProved, [171, 164, 20], []⟩,
  ⟨"DIRECT_DECORATION_WAVE_PROOF_USE_LEDGER", .openGoal, [150, 149, 285, 286, 288], []⟩,
  ⟨"TERMINAL_LOCAL_KL_KKL_ALIGNMENT_RECORD", .ledgerProved, [171, 167, 183], [296]⟩,
  ⟨"TERMINAL_SEAM_NORMALIZED_PATH_LIFT", .ledgerProved, [297, 167, 183], []⟩,
  ⟨"TERMINAL_ANCHOR_COLLAR_OR_RESTRICTION_OBSTRUCTION", .ledgerProved, [297, 171, 295, 173, 167, 298, 184, 185, 174, 181, 178, 285], []⟩,
  ⟨"NONPROPER_LABEL_HULL_PULLBACK_NO_GO", .ledgerProved, [], []⟩,
  ⟨"GENERAL_ANNULUS_IMMERSION_LOWER_STRIP_NO_GO", .ledgerProved, [], []⟩,
  ⟨"COMMON_COORDINATE_NESTED_ANNULUS_OUTER_CAP", .ledgerProved, [280, 175, 281], []⟩,
  ⟨"END_BLOWUP_PROJECTION_NO_GO", .ledgerProved, [235], []⟩,
  ⟨"FIXED_ITERATE_END_FIBER_EXTENSION", .ledgerProved, [], []⟩,
  ⟨"FINITE_CYLINDER_COMMUTING_ITERATE_LIFT", .ledgerProved, [], []⟩,
  ⟨"FIXED_BASE_CONNECTED_IMAGE_TARGET_UNIQUENESS", .ledgerProved, [], []⟩,
  ⟨"INTERIOR_PULLBACK_COMPONENT_FORCING", .ledgerProved, [305, 306], []⟩,
  ⟨"FUTURE_OBSERVABLE_COMPACTIFICATION", .ledgerProved, [], []⟩,
  ⟨"FUTURE_FAITHFUL_END_TOPOLOGY", .ledgerProved, [308], []⟩,
  ⟨"VIRTUAL_PROOF_USE_TRACE_SELECTOR", .ledgerProved, [309], []⟩,
  ⟨"DEMAND_CLOSED_RETURN_ATLAS_COMPILER", .ledgerProved, [153], []⟩,
  ⟨"RETURN_ATLAS_ENLARGEMENT_NATURALITY", .ledgerProved, [311], []⟩,
  ⟨"FINITE_GEOMETRIC_SATURATION", .ledgerProved, [], []⟩,
  ⟨"CONNECTED_CARRIER_NO_MINIMUM", .ledgerProved, [], []⟩,
  ⟨"QUADRATIC_PROTECTED_ACCESS_COLLISION", .ledgerProved, [139, 313], []⟩,
  ⟨"AUGMENTED_ATOM_COMMON_DOMAIN", .ledgerProved, [16, 222], []⟩,
  ⟨"AUGMENTED_PACKET_CLOSURE_AUDIT", .ledgerProved, [], []⟩,
  ⟨"CELLWISE_PACKET_PORT_CERTIFICATE", .ledgerProved, [317, 316], []⟩,
  ⟨"PARALLEL_REPLICATION_CRITERION", .ledgerProved, [], []⟩,
  ⟨"TOPOLOGY_REPLICATION_NO_GO", .ledgerProved, [65], []⟩,
  ⟨"CONDITIONAL_TREE_REPLICATION_CALIBRATION", .ledgerProved, [75, 63, 319, 73], []⟩,
  ⟨"DISCOUNTED_DUHAMEL", .ledgerProved, [], []⟩,
  ⟨"DISCOUNTED_ENTROPY_ABSORPTION", .ledgerProved, [322], []⟩,
  ⟨"ENTROPY_THRESHOLD_NO_GO", .ledgerProved, [322], []⟩,
  ⟨"CHART_CYCLE_OBSTRUCTION", .ledgerProved, [], []⟩,
  ⟨"RESPONSE_GLUE_CALCULUS", .ledgerProved, [], []⟩,
  ⟨"PORT_FUTURE_CLOSURE_NO_GO", .ledgerProved, [239], []⟩,
  ⟨"WAD_DOMINATION_RESPONSE", .ledgerProved, [326], []⟩,
  ⟨"FIXED_BLOCK_SPECTRAL_COMPARISON", .ledgerProved, [239, 326], []⟩,
  ⟨"VALUE_RESPONSE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"VALUE_FEATURE_ROWSPACE", .ledgerProved, [], []⟩,
  ⟨"PRIMITIVE_VALUE_AFFINE_CONTRACTION", .ledgerProved, [12, 34], []⟩,
  ⟨"CLONED_VALUE_BLOCK_CONTRACTION", .ledgerProved, [12, 34, 36], []⟩,
  ⟨"PRIMITIVE_INTEGER_ENTROPY_GAP", .ledgerProved, [], []⟩,
  ⟨"VARIABLE_CLONE_BLOCK_CONTRACTION", .ledgerProved, [12, 34, 36, 334], []⟩,
  ⟨"PERTURBED_CLONE_CONTRACTION", .ledgerProved, [36, 334], []⟩,
  ⟨"BOUNDED_ENTROPY_EIGENCONE", .ledgerProved, [36, 334], []⟩,
  ⟨"UNBOUNDED_DIMENSION_ENTROPY_NO_GO", .ledgerProved, [], []⟩,
  ⟨"EXACT_CORRIDOR_CLONE_CRITERION", .ledgerProved, [], []⟩,
  ⟨"ENDPOINT_DEFECT_ABSORPTION", .ledgerProved, [339], []⟩,
  ⟨"FINITE_CORRIDOR_CLONE_UNION", .ledgerProved, [339], []⟩,
  ⟨"CROSS_SECTION_DAG_EQUIVALENCE", .ledgerProved, [], []⟩,
  ⟨"CLONE_STRONG_CONNECTIVITY", .ledgerProved, [], []⟩,
  ⟨"ROBUST_CLONE_PRIMITIVITY", .ledgerProved, [343], []⟩,
  ⟨"PRIMITIVE_BASE_CLONE_NO_GO", .ledgerProved, [], []⟩,
  ⟨"FINITE_STATE_CORRIDOR_CERTIFICATE", .ledgerProved, [339, 340, 341, 342, 344], []⟩,
  ⟨"FINITE_STATE_CORRIDOR_VALUE_COROLLARY", .ledgerProved, [346, 12, 34, 335], []⟩,
  ⟨"FRAMED_RETURN_SPECTRAL_INVARIANCE", .ledgerProved, [], []⟩,
  ⟨"PERMUTATION_COCYCLE_GAUGE", .ledgerProved, [], []⟩,
  ⟨"IRREDUCIBLE_TRANSFER_ENTROPY_DICHOTOMY", .ledgerProved, [], []⟩,
  ⟨"ZERO_ENTROPY_SHEAR_NORMAL_FORM", .ledgerProved, [350], []⟩,
  ⟨"DEFECT_RUN_DECOMPOSITION", .ledgerProved, [349], []⟩,
  ⟨"ZERO_ENTROPY_SHEAR_NO_GO", .ledgerProved, [], []⟩,
  ⟨"BOOLEAN_SUPPORT_FUNCTOR", .ledgerProved, [], []⟩,
  ⟨"SUPPORT_AUTOMATON_PUMPING", .ledgerProved, [354], []⟩,
  ⟨"BOUNDED_BRANCH_SUPPORT_WITNESS", .ledgerProved, [355, 350, 348], []⟩,
  ⟨"FUTURE_EQUIVALENCE_AUTOMATON", .ledgerProved, [], []⟩,
  ⟨"FINITE_HORIZON_LANGUAGE_NO_GO", .ledgerProved, [357], []⟩,
  ⟨"BOUNDED_MEMORY_AUTOMATON", .ledgerProved, [357], []⟩,
  ⟨"COUNTER_SAFE_PUMPING", .ledgerProved, [], []⟩,
  ⟨"MEMORY_PROJECTION_PUMPING_NO_GO", .ledgerProved, [360, 358], []⟩,
  ⟨"ADDITIVE_COUNTER_MEMORY_NO_GO", .ledgerProved, [358], []⟩,
  ⟨"REVERSE_WORD_STACK_MODEL", .ledgerProved, [357], []⟩,
  ⟨"DISCRETE_SIDE_DATA_COMPACTNESS_NO_GO", .ledgerProved, [], []⟩,
  ⟨"COUNTABLE_FOLLOWER_STONE_COMPACTIFICATION", .ledgerProved, [], []⟩,
  ⟨"SOURCE_FUTURE_QUOTIENT", .ledgerProved, [357], []⟩,
  ⟨"MARKOV_SIGNATURE_AUTOMATON", .ledgerProved, [366], []⟩,
  ⟨"WAD_TRANSPORT_QUOTIENT_CRITERION", .ledgerProved, [], []⟩,
  ⟨"WAD_FUTURE_OBSERVABILITY", .ledgerProved, [], []⟩,
  ⟨"PURE_CORRIDOR_MACRO", .ledgerProved, [], []⟩,
  ⟨"COUNTER_STACK_SAFE_LOOP", .ledgerProved, [360], []⟩,
  ⟨"H3_SYMBOLIC_SIDE_COMPACTNESS", .ledgerProved, [308], []⟩,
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
  ⟨"MAPPING_TELESCOPE", .openGoal, [233, 58, 57], []⟩,
  ⟨"FINITE_HORIZON_ASSEMBLY", .openGoal, [373, 234, 155, 156], []⟩,
  ⟨"H1_FINITE_HORIZON_INFLATION", .openGoal, [48, 49, 50, 51, 52, 54, 373, 55, 56, 57, 58, 374, 59, 60, 61], []⟩,
  ⟨"H1_CELL_TREE_EXTRACTION", .openGoal, [74, 320], []⟩,
  ⟨"H1_ANALYTIC_ACCESS_REALIZATION", .openGoal, [376, 375, 9, 75, 319, 73], []⟩,
  ⟨"H1_MARKED_CONSTRUCTION", .openGoal, [37, 40, 41, 42, 375, 67, 75, 319, 320, 321, 376, 377], []⟩,
  ⟨"KKL_STATIONARY_TWO_PULLBACK_PASS_THROUGH", .openGoal, [128, 209, 122], []⟩,
  ⟨"KKL_STATIONARY_FINAL_PASS_THROUGH_PATH_EXTRACTION", .openGoal, [128, 379, 124], []⟩,
  ⟨"KKL_STATIONARY_FINAL_INCIDENCE_REFINEMENT", .openGoal, [128, 379, 124, 125, 380, 296], []⟩,
  ⟨"KKL_STATIONARY_NESTED_INCIDENCE_ORDER", .openGoal, [381], []⟩,
  ⟨"KKL_STATIONARY_FIXED_PAIR_PROPER_RESTRICTION", .openGoal, [381, 382, 296, 285], []⟩,
  ⟨"TERMINAL_STATIONARY_RESTRICTION_KL_PUZZLE_SELECTOR", .openGoal, [383, 171, 167, 298], []⟩,
  ⟨"TERMINAL_WAVE_KL_CONNECTING_SUBFAMILY", .openGoal, [296, 171, 190, 383, 384], []⟩,
  ⟨"TERMINAL_WAVE_CREST_TO_KL_SKIPPING_BINDER", .openGoal, [385, 171, 167, 298, 182, 212], []⟩,
  ⟨"TERMINAL_KL_SUBMULTICURVE_BINDER_SELECTOR", .openGoal, [385, 386, 190, 296], []⟩,
  ⟨"TERMINAL_TAGGED_ENDPOINT_ACCESS_MATCH", .openGoal, [171, 298, 185, 296], []⟩,
  ⟨"WAVE_TO_KL_ADDRESS_ACCESS_SELECTOR", .openGoal, [293, 294, 178, 297, 179, 182, 188, 385, 387, 388, 299, 296], []⟩,
  ⟨"DIRECT_DECORATION_CANONICAL_KL_STAGE_ALIGNMENT", .openGoal, [296, 177, 292, 389, 283, 176, 175], []⟩,
  ⟨"DIRECT_DECORATION_RELATION_PROPER_PATH_END_INTERVAL_CLASSIFICATION", .openGoal, [390, 284, 285, 15, 278, 175, 300, 155], []⟩,
  ⟨"DIRECT_DECORATION_CANONICAL_KL_RELATION_PROPER_END_RESPONSE", .openGoal, [391, 34, 330, 331, 328, 327, 249], []⟩,
  ⟨"DIRECT_DECORATION_OUTER_CAP_FOOTPRINT", .openGoal, [275, 276, 277, 278, 279, 283, 175, 301, 392], []⟩,
  ⟨"DIRECT_DECORATION_FINAL_ROOT_RELATION_NO_BIRTH", .openGoal, [391, 276, 224, 156, 312], []⟩,
  ⟨"DIRECT_DECORATION_PSEUDO_PIECE_PATH_LIFT_EXHAUSTION", .openGoal, [275, 276, 277, 300, 175, 279, 283, 393, 394], []⟩,
  ⟨"DIRECT_DECORATION_ALL_DEPTH_CONTACT_CLOSURE", .openGoal, [176, 252, 253, 265, 266, 268, 275, 276, 395], []⟩,
  ⟨"FINITE_LIVE_COMMON_REFINEMENT_FRONTIER", .openGoal, [396, 257], []⟩,
  ⟨"DIRECT_DECORATION_TRACE_WELDING_COMPACTNESS", .openGoal, [176, 396, 254, 258, 263, 264, 269], []⟩,
  ⟨"DIRECT_DECORATION_TRACE_COLLAR_REALIZATION", .openGoal, [176, 172, 224, 241, 243, 251, 252, 253, 254, 260, 261, 262, 396, 397, 398, 268, 269], []⟩,
  ⟨"END_PLUMBING_TRACE_RESPONSE_CONTROL", .openGoal, [239, 241, 242, 243, 244, 245, 247, 248, 249, 250, 258, 261, 262, 263, 399, 396, 397, 398], []⟩,
  ⟨"H2_RESPONSE_REALIZATION", .openGoal, [377, 326, 239, 327, 328, 329, 71, 18, 63, 400], []⟩,
  ⟨"H2_VIRTUAL_CORE_COCYCLE_REALIZATION", .openGoal, [376, 377, 375, 348, 34], []⟩,
  ⟨"H2_UNIFORM_CORE_WAD_DIMENSION", .openGoal, [402, 368, 369, 338], []⟩,
  ⟨"H2_VIRTUAL_CORRIDOR_GRAPH_REALIZATION", .openGoal, [377, 402, 403, 34, 9, 339, 340, 341, 342, 344, 345, 346, 338], []⟩,
  ⟨"H2_VIRTUAL_CLONE_REALIZATION", .openGoal, [404, 34, 35, 36, 334, 335, 336, 337, 338, 328], []⟩,
  ⟨"H2_UNIFORM_COUNTER_FOLLOWER", .openGoal, [376, 377, 375, 402, 357, 358, 359, 360, 361, 362, 363, 371], []⟩,
  ⟨"H2_MEMORY_SAFE_PUMPING_COMPILATION", .openGoal, [406, 361, 370, 371], []⟩,
  ⟨"H2_VIRTUAL_SUPPORT_AUTOMATON", .openGoal, [376, 377, 375, 406, 403, 407, 366, 367, 368, 369, 370, 371, 348, 354, 355, 356, 351, 353, 34, 402], []⟩,
  ⟨"H2_VIRTUAL_TRANSFER_TRICHOTOMY", .openGoal, [377, 408, 405, 349, 350, 351, 352, 353, 332, 70], []⟩,
  ⟨"H2_VALUE_FEATURE_REALIZATION", .openGoal, [12, 328, 330, 331, 332, 333, 335, 405, 409, 401], []⟩,
  ⟨"H2_CALIBRATION", .openGoal, [378, 62, 63, 18, 71, 401, 410, 64, 65, 66], []⟩,
  ⟨"H2_CHART_CYCLE_EXPANSION", .openGoal, [401, 325], []⟩,
  ⟨"H2_FORWARD_CONTRACTION_CALIBRATION", .openGoal, [46, 47, 411, 325, 412], []⟩,
  ⟨"H2_CONE_CALIBRATION", .openGoal, [43, 44, 45, 46, 411, 413, 65, 66, 325, 326, 412], []⟩,
  ⟨"H2_DISCOUNTED_ERROR_CHARGE", .openGoal, [401, 410, 323, 324, 73], []⟩,
  ⟨"H2_SUMMABILITY", .openGoal, [378, 411, 17, 70, 73, 323, 324, 415], []⟩,
  ⟨"H2_VIRTUAL_SECTION4_INTERFACE", .openGoal, [377, 13, 75, 76, 10, 78], []⟩,
  ⟨"H2_VIRTUAL_TAME_FULL_RETURN", .openGoal, [417, 375, 405, 14, 12, 328, 79, 80, 81, 82, 83], []⟩,
  ⟨"VIRTUAL_ROOT_CARRIER_SEPARATION", .openGoal, [376, 138, 139, 140], []⟩,
  ⟨"VIRTUAL_REACHED_CYLINDER_COMPONENT_EXHAUSTION", .openGoal, [176, 306, 307], []⟩,
  ⟨"VIRTUAL_CYLINDER_TARGET_ADDRESS_SELECTOR", .openGoal, [176, 224, 306, 420], []⟩,
  ⟨"VIRTUAL_WAVE_DEMAND_SCHEMA", .openGoal, [150, 151], []⟩,
  ⟨"VIRTUAL_FINITE_WORD_ROOT_PORTRAIT_AUTHORIZATION", .openGoal, [228, 223, 155, 224, 421, 422], []⟩,
  -- Open: whole-trace cofinality exactly on singleton, finite-stage-interior footprints.
  -- Retain ordinary/one-sided sector tracks, full impression equality and separate protection.
  -- Merged PR #156, NOTE.md Section 5 (referee comment 7192034131): actual ambient
  -- q=2,n=1 real 3/9 Misiurewicz all-left address has two distinct prime ends 1/3 and 2/3
  -- with the same impression {alpha}; the universal whole-trace clause is false.
  -- See research/independent_audits/decoration_end_cofinality_20261126/NOTE.md.
  ⟨"DIRECT_DECORATION_END_PRIME_END_COFINALITY", .openGoal, [176], []⟩,
  ⟨"VIRTUAL_END_BLOWUP_REALIZATION", .openGoal, [423, 424, 303, 236, 304], []⟩,
  ⟨"VIRTUAL_DISCONNECTED_MARKING_TRANSFER", .openGoal, [176, 224, 305, 421, 423, 424, 425], []⟩,
  ⟨"VIRTUAL_CANTOR_PACKAGE_REALIZATION", .openGoal, [176, 224, 426], []⟩,
  ⟨"VIRTUAL_PREFIX_LOCAL_SCALE_SELECTOR", .openGoal, [158, 159, 312, 160, 161, 162, 164, 427], []⟩,
  ⟨"VIRTUAL_RETURN_BASE_ATLAS", .openGoal, [157, 158, 159, 428, 314, 221, 139], []⟩,
  ⟨"VIRTUAL_RETURN_BRANCH_LANGUAGE", .openGoal, [153, 311, 312, 429, 422], []⟩,
  ⟨"VIRTUAL_PROVISIONAL_COMPLEMENT_PAIR", .openGoal, [430, 154, 138, 61, 221, 139], []⟩,
  ⟨"VIRTUAL_ACCESS_ACTION_CERTIFICATE", .openGoal, [431, 155, 58, 48, 221], []⟩,
  ⟨"VIRTUAL_WAVE_MARKED_CORRESPONDENCE", .openGoal, [430, 431, 432, 156], []⟩,
  ⟨"VIRTUAL_WAVE_HORIZON_CERTIFICATE", .openGoal, [150, 151, 433], []⟩,
  ⟨"VIRTUAL_UNPROTECTED_ATOM_EXPOSURE", .openGoal, [149, 434, 317], []⟩,
  ⟨"VIRTUAL_AUGMENTED_ATOM_PORT_CERTIFICATE", .openGoal, [149, 434, 435, 317, 316], []⟩,
  ⟨"VIRTUAL_COMMON_FREE_COMPONENT", .openGoal, [149, 222, 316, 436], []⟩,
  ⟨"VIRTUAL_PROTECTED_ROUTING_CERTIFICATE", .openGoal, [149, 419, 221, 222, 437], []⟩,
  ⟨"VIRTUAL_CANONICAL_INTERFACE_CARRIER", .openGoal, [376, 419, 149, 313, 314, 315, 221, 438], []⟩,
  ⟨"VIRTUAL_CORRIDOR_PAIR_NATURALITY", .openGoal, [439, 419, 377, 145, 146], []⟩,
  ⟨"VIRTUAL_ATTACHMENT_RESOLUTION", .openGoal, [439, 376, 377, 419, 147, 148, 145, 146], []⟩,
  ⟨"VIRTUAL_BOUNDED_ATTACHMENT_SUPPORT", .openGoal, [377, 58, 137, 140, 15, 144, 145, 146, 148, 440, 441], []⟩,
  ⟨"H2_VIRTUAL_LONG_ITERATE_WAVE", .openGoal, [417, 377, 375, 133, 132, 56, 58, 86, 87, 135, 136, 137, 138, 139, 419, 140, 141, 142, 143, 144, 442, 134], []⟩,
  ⟨"H2_ENTROPY_DICHOTOMY", .openGoal, [378, 416, 417, 418, 443, 77, 405, 409, 68], []⟩,
  ⟨"MBTT", .openGoal, [378, 411, 413, 414, 416, 444], []⟩,
  ⟨"H3_COERCIVITY", .openGoal, [378, 445, 39, 372], []⟩,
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
  ⟨"H4_RIGIDITY", .openGoal, [446], []⟩,
  ⟨"CONDITIONAL_REDUCTION", .ledgerProved, [0, 39], [378, 445, 446, 447]⟩,
  ⟨"UNIVERSAL_PROTECTED_TOWER_CLOSURE", .openGoal, [378, 445, 446, 447], []⟩,
  ⟨"UPTCR_IMPLIES_MLC", .ledgerProved, [0, 39], [449]⟩,
  ⟨"UPTCR_CROSS_VALIDATION", .ledgerProved, [39, 87, 314, 315], [449]⟩,
  ⟨"TERMINAL_NONLC_HUBBARD_CARRIER_PROPER", .openGoal, [21, 166], []⟩,
  ⟨"KKL_STATIONARY_MARKED_FIXED_END_PAIR_CERTIFICATE", .openGoal, [197, 198, 191], []⟩,
  ⟨"KKL_STATIONARY_TYPED_PAIRED_WAVE_REALIZATION", .openGoal, [198, 117, 192, 191], []⟩,
  ⟨"KKL_STATIONARY_BL0_UNIFORM_SURVIVOR_RESPONSE", .openGoal, [196, 454, 195], []⟩,
  ⟨"KKL_STATIONARY_SURVIVOR_EXCLUSION_OR_CHARGE", .openGoal, [199, 200, 455], []⟩,
  ⟨"KKL_STATIONARY_UNIFORM_COLLAR_EXIT_CHARGE", .openGoal, [201, 202], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_PHYSICAL_ROOT", .ledgerProved, [99, 98], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION", .ledgerProved, [458], [100, 101, 102]⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT_CUTPOINT_ONLY", .ledgerProved, [99, 98], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_COMPLEMENT", .ledgerProved, [460], [100, 101]⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_DEPTH_H_PHYSICAL_ROOT", .ledgerProved, [99, 98], []⟩,
  ⟨"KKL_STATIONARY_PROOF_USED_PREDECESSOR_SELECTION_DEPTH_H", .ledgerProved, [462], [102]⟩,
  ⟨"KKL_STATIONARY_SELECTED_PREDECESSOR_TERMINAL_VERTEX_SATURATION", .openGoal, [103, 21, 99, 108, 110], []⟩,
  ⟨"KKL_STATIONARY_PREDECESSOR_ENDPOINT_GATE_COHERENCE", .openGoal, [99, 104, 105, 100, 101, 102], []⟩,
  ⟨"DIRECT_DECORATION_TILE_CENTRAL_OVERLAP_REFLECTION", .openGoal, [20], []⟩,
  ⟨"DIRECT_DECORATION_DEGREE_ONE_PSEUDO_EMBEDDING", .openGoal, [20, 274, 280, 275], []⟩,
  ⟨"ESCAPE_RETURN_KL_PSEUDOPIECE_CONFORMAL_IDEAL_BOUNDARY", .openGoal, [178, 160], []⟩,
  ⟨"VIRTUAL_VERTEX_PACKAGE_SELECTOR", .openGoal, [163, 164, 162, 427, 434, 310], []⟩,
  ⟨"VIRTUAL_SCALE_TO_PUZZLE_SELECTOR", .openGoal, [428, 434, 310, 469], []⟩,
  ⟨"VIRTUAL_ATTACHMENT_FREE_ANCHOR", .openGoal, [439, 376, 377, 419, 147, 148], []⟩,
  ⟨"MLC", .openGoal, [0, 378, 445, 446, 447, 448], []⟩,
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

/-- The 323 documentary proved nodes have no direct *ordinary*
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

theorem exact_ledger_size : claims.size = 484 := by decide +kernel
theorem imported_count : countWith .sourceImported = 45 := by decide +kernel
theorem documentary_proved_count : countWith .ledgerProved = 323 := by decide +kernel
theorem open_count : countWith .openGoal = 116 := by decide +kernel
theorem recorded_dependency_count : dependencyCount = 1052 := by decide +kernel
theorem recorded_conditional_count : conditionalPaperProofCount = 17 := by decide +kernel
theorem open_frontier_count : unblockedOpenCount = 21 := by decide +kernel
theorem acyclic_including_hypotheses : edgesPointBackward = true := by decide +kernel
theorem documentary_proved_deps_not_open :
    ordinaryProofDependenciesClosed = true := by decide +kernel

/-- The main research gates remain OPEN in the canonical ledger. -/
theorem terminal_research_gates_remain_open :
    ((claims[378]!).id = "H1_MARKED_CONSTRUCTION" ∧
     (claims[378]!).status = .openGoal) ∧
    ((claims[411]!).id = "H2_CALIBRATION" ∧
     (claims[411]!).status = .openGoal) ∧
    ((claims[446]!).id = "H3_COERCIVITY" ∧
     (claims[446]!).status = .openGoal) ∧
    ((claims[447]!).id = "H4_RIGIDITY" ∧
     (claims[447]!).status = .openGoal) ∧
    ((claims[449]!).id = "UNIVERSAL_PROTECTED_TOWER_CLOSURE" ∧
     (claims[449]!).status = .openGoal) ∧
    ((claims[472]!).id = "MLC" ∧
     (claims[472]!).status = .openGoal) := by
  decide +kernel

/-- The conditional implication is recorded as documentary proved,
    but its single hypothesis is the still-open universal package. -/
theorem terminal_conditional_hypothesis_is_explicit :
    (claims[450]!).id = "UPTCR_IMPLIES_MLC" ∧
    (claims[450]!).status = .ledgerProved ∧
    (claims[450]!).assumptions =
      [449] := by
  decide +kernel

#print axioms exact_ledger_size
#print axioms acyclic_including_hypotheses
#print axioms terminal_research_gates_remain_open
#print axioms terminal_conditional_hypothesis_is_explicit

end LoopsFormal.ResearchLedger
