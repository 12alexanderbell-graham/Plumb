"""Plumb Engine 3 — Real-toolchain verifiers for intervals, physics, chemistry, biology, and empirical inquiry.

This module is the single public entry point for Plumb's five non-Lean numerical and empirical
verifiers. The full implementations live in focused domain submodules under `engines/_empirical/`
(`common.py`, `intervals.py`, `physics.py`, `chemistry.py`, `biology.py`, and `b6e6.py`) and are
re-exported here so every caller in the platform, CLI, demos, and adversarial suite works unchanged.
"""
from __future__ import annotations

from ._empirical.common import *  # noqa: F401,F403
from ._empirical.common import (  # noqa: F401
    ENGINE_SHA,
    PLUMB_ROOT,
    _VALID_ELEMENTS,
    _alpha_normalize_ast,
    _collect_loaded_names,
    _copy_staged_for_challenge,
    _is_num_const,
    _is_pure_dead_rhs,
    _is_strict_int,
    _prune_dead_block,
    _run_challenge_with_same_basename,
    _run_challenges_batch_with_same_basename,
    _run_internal_sandboxed,
    _run_scripts_batch,
    _run_untrusted_python,
    _semantic_python_ast_sha256,
    _wasserstein_1d,
)
from ._empirical.intervals import (  # noqa: F401
    _OCI_ARB_SCRIPT,
    _canon_interval_exact_val,
    _flint_binary_sha256,
    _sbx_verify_interval,
    _verify_interval_instance_matches_cert,
    verify_interval_enclosure,
)
from ._empirical.physics import (  # noqa: F401
    _has_numerical_integration_structure,
    _has_zero_on_traj_dynamic_cancellation,
    _sbx_verify_physics_calibration,
    _verify_mms_ode_trajectory,
    _verify_solver_ode_trajectory,
    _violates_linear_scaling_homogeneity,
    verify_compiled_physics_solver_protocol,
    verify_physics_numerics,
)
from ._empirical.chemistry import (  # noqa: F401
    SpectralTrace,
    _DRIFT_Q_CACHE,
    _SAVGOL_KERNEL_CACHE,
    _is_affine_blank_clone,
    _parse_cif_float,
    _sbx_verify_chem_manifest,
    _validate_assay_file_format,
    _validate_cif_file,
    _validate_irc_endpoints_file,
    _validate_jcamp_dx_file,
    _validate_qm_output_log,
    _validate_xyz_file,
    verify_chemistry_manifest_and_assay,
)
from ._empirical.biology import (  # noqa: F401
    _adjust_pvalues,
    _check_multiplicity_floor,
    _sbx_analyze_bio_raw_csv,
    _script_consumes_challenge_seed,
    check_missingness_imbalance,
    create_signed_commitment_receipt,
    general_effect_sizes,
    multi_arm_anova_permutation,
    survival_logrank_test,
    verify_biology_artifact,
    verify_commitment_receipt,
)
from ._empirical.b6e6 import (  # noqa: F401
    _B6E6_CANONICAL_OUTCOME_NAMES,
    _B6E6_EXCLUDED_OUTCOME_COLS,
    _csv_rows_to_bytes_generic,
    _select_b6e6_outcome_column,
    _validate_engineering_doc_file,
    _verify_b6e6_analysis_table_causal,
    resolve_causal_columns,
    verify_b6e6_artifact,
)
from ._empirical.b6e6_causal import (  # noqa: F401
    compute_staggered_did_att,
    verify_causal_dag_specification,
)
