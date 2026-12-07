"""A narrower trusted bootstrap preserves the independent reader's results."""

import pytest


@pytest.mark.parametrize(
    "text",
    [
        "theorem t : True := by trivial\n",
        "def x : Nat := 1\ntheorem t : x = 1 := rfl\n",
        "namespace N\nvariable {α : Type}\ntheorem t (x : α) : x = x := rfl\nend N\n",
        "example : True := by trivial\nexample : Nat := 1\n",
        "module\npublic import Init\npublic theorem t : True := by trivial\n",
        "set_option maxRecDepth 200 in\ntheorem t : True := by trivial\n",
        "import Lean\ndef n : Nat := 1\ntheorem t : n = n := rfl\n",
        "import ReaderPlugin\ntheorem t : initialTruth := True.intro\n",
        "def steps : Nat → Nat\n | 0 => 0\n | n+1 => steps n + 1\n"
        "theorem t : steps 0 = 0 := rfl\n",
        '#eval IO.println "must be refused"\n',
    ],
)
def test_live_reader_bootstrap_matches_pinned_baseline(reader_startup_oracle, text):
    """Declarations, statements, failures and emitted module bytes stay identical."""
    expected, actual = reader_startup_oracle(text)
    if text.startswith("#eval"):
        assert "exit 4" in expected["message"]
        assert not expected["module_files"]
        assert "failed_at" in expected["report"]
    else:
        assert expected["message"] == ""
        assert "ReaderSubject.olean" in expected["module_files"]
        assert isinstance(expected["report"]["declarations"], list)
    actual["report"].pop("timing_ns", None)
    assert actual == expected


def test_live_reader_records_diagnostic_native_phase_times(reader_startup_oracle):
    """Native monotonic timings split header loading from command/output work."""
    _, actual = reader_startup_oracle("theorem t : True := by trivial\n")
    timing = actual["report"].get("timing_ns")
    assert isinstance(timing, dict)
    assert set(timing) == {"main", "before_header", "header", "commands", "write"}
    assert all(type(value) is int and value >= 0 for value in timing.values())
    assert timing["main"] == sum(
        value for key, value in timing.items() if key != "main"
    )


@pytest.mark.parametrize("rest", ["def n : Nat := 1\n", "  <;> trivial\n"])
def test_live_reader_rest_boundary_matches_pinned_baseline(reader_startup_oracle, rest):
    """The second parse accepts a command boundary and refuses a continuing proof."""
    expected, actual = reader_startup_oracle(
        "theorem t : True := by\n  trivial\n", rest
    )
    if rest.startswith("  "):
        assert "exit 4" in expected["message"]
        assert not expected["module_files"]
    else:
        assert expected["message"] == ""
        assert expected["module_files"]
    actual["report"].pop("timing_ns", None)
    assert actual == expected
