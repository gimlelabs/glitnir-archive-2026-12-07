"""A two-worker qualification is stronger than two successful exit codes."""

import pytest


def test_qualification_requires_equal_complete_checks_and_real_overlap(
    mathlib_benchmark_script, qualification_evidence
):
    """Full semantics, resource settings, both kinds of overlap and cleanup qualify."""
    mathlib_benchmark_script.validate_qualification(*qualification_evidence)


@pytest.mark.parametrize(
    "mutation",
    [
        "scratch",
        "missing_scratch",
        "scratch_error",
        "wrong_scratch_root",
        "wrong_command",
        "budget",
        "binding",
        "helper",
        "unreaped",
        "failed_batch",
        "missing_tree",
        "descendant",
        "unknown_descendant",
        "no_process_overlap",
        "no_check_overlap",
        "one_lean",
        "serial_overlap",
        "duplicate_theorem",
        "different_input",
    ],
)
def test_qualification_refuses_partial_or_incomparable_success(
    mathlib_benchmark_script, qualification_evidence, mutation
):
    """Individual successes cannot compensate for a failed qualification boundary."""
    results, _reports, batches, _settings, control = qualification_evidence
    if mutation == "scratch":
        batches[1]["commands"][1]["post_reap_scratch"]["remaining_directories"] = [
            "left-behind"
        ]
    elif mutation == "missing_scratch":
        del batches[1]["commands"][1]["post_reap_scratch"]
    elif mutation == "scratch_error":
        batches[1]["commands"][1]["post_reap_scratch"]["error"] = "unreadable"
    elif mutation == "wrong_scratch_root":
        batches[1]["commands"][1]["post_reap_scratch"]["root"] = "tmp/other"
    elif mutation == "wrong_command":
        batches[1]["commands"][1]["command"] = "heavy-concurrent-1"
    elif mutation == "budget":
        for result in results:
            result["settings"]["lean_memory_mb"] = 8192
    elif mutation == "binding":
        control["reader_source_sha256"] = "c" * 64
    elif mutation == "helper":
        for result in results:
            result["helper_sha256"]["ProjectReplay.lean"] = "c" * 64
    elif mutation == "unreaped":
        batches[1]["commands"][0]["leader_reaped"] = False
    elif mutation == "failed_batch":
        batches[1]["status"] = "failed"
    elif mutation == "missing_tree":
        batches[1]["process_tree"]["root_identity_bound"] = False
    elif mutation == "descendant":
        batches[1]["commands"][1]["process_tree"]["remaining_observed_descendants"] = 1
    elif mutation == "unknown_descendant":
        batches[1]["commands"][1]["process_tree"]["unresolved_observed_descendants"] = 1
    elif mutation == "no_process_overlap":
        batches[1]["commands"][1]["launch_offset_s"] = 10
        batches[1]["commands"][1]["reaped_offset_s"] = 11
    elif mutation == "no_check_overlap":
        results[3]["check_started_monotonic_s"] = 20
        results[3]["check_ended_monotonic_s"] = 25
    elif mutation == "one_lean":
        batches[1]["process_tree"]["sampled_max_lean_processes"] = 1
    elif mutation == "serial_overlap":
        batches[0]["commands"][0]["reaped_offset_s"] = 6
    elif mutation == "duplicate_theorem":
        results[0]["theorems"][0]["name"] = "polynomial_01"
    else:
        results[1]["input_map_identity"] = "e" * 64
    with pytest.raises(ValueError):
        mathlib_benchmark_script.validate_qualification(*qualification_evidence)
