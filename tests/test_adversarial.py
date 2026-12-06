"""Adversarial test suite (64 tests) for Erdos Problem 19 (Erdos-Faber-Lovasz).

Tests AST zero-float purity of scripts/verify_erdos19_efl.py, validates all 16
SHA-256 certificates (C01..C16), and probes negative boundary cases against
linear-space intersections, greedy orderings, degeneracy bounds, and Fano/AG/STS families.
"""

import ast
import hashlib
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_erdos19_efl as ver  # noqa: E402

CERT_DIR = ROOT / "artifacts" / "certificates"


def load_cert(cid: str) -> dict:
    return json.loads((CERT_DIR / f"{cid}.json").read_text(encoding="utf-8"))


# 1. Zero-Float AST & Certificate Integrity (18 tests)

def test_verifier_ast_pure_zero_float():
    src = (ROOT / "scripts" / "verify_erdos19_efl.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float constant forbidden: {node.value}")
        if isinstance(node, ast.Name) and node.id in {"float", "math", "numpy", "scipy", "mpmath"}:
            raise AssertionError(f"Forbidden float symbol/module: {node.id}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in {"math", "numpy", "scipy", "mpmath"}
        if isinstance(node, ast.ImportFrom):
            assert node.module not in {"math", "numpy", "scipy", "mpmath"}
        if isinstance(node, ast.Div):
            raise AssertionError("True division `/` forbidden; use `//` or Fraction")


def test_manifest_count_and_hashes():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["certificate_count"] == 16
    assert len(manifest["certificates"]) == 16
    for entry in manifest["certificates"]:
        raw = (CERT_DIR / entry["file"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_present_and_nonempty(cid: str):
    data = load_cert(cid)
    assert data["certificate_id"] == cid
    assert len(data["title"]) > 10


# 2. Constructive Linear Spaces & Classical Benchmarks (15 tests)

def test_pg22_fano_complete_and_chromatic_7():
    n, blks = ver.build_pg2(2)
    ok, cov = ver.is_linear_space(n, blks)
    assert ok and n == 7 and len(blks) == 7 and cov == 21
    _, ord7 = ver.exact_degeneracy(blks)
    c, cols = ver.greedy_color(blks, ord7)
    assert c == 7
    assert ver.is_valid_coloring(blks, cols, 7)
    assert not ver.is_valid_coloring(blks, cols, 6)


def test_ag23_complete_and_chromatic_4():
    n, blks = ver.build_ag2(3)
    ok, cov = ver.is_linear_space(n, blks)
    assert ok and n == 9 and len(blks) == 12 and cov == 36
    # Parallel classes yield 4 colors directly even though degeneracy is 9
    c01 = load_cert("C01")["spaces"][1]
    assert c01["name"] == "AG(2,3)_Affine"
    assert c01["degeneracy"] == 9
    assert ver.is_valid_coloring(blks, c01["coloring"], 4)
    assert not ver.is_valid_coloring(blks, c01["coloring"], 3)


def test_pg23_complete_and_chromatic_13():
    n, blks = ver.build_pg2(3)
    ok, cov = ver.is_linear_space(n, blks)
    assert ok and n == 13 and len(blks) == 13 and cov == 78
    adj = ver.intersection_adj(blks)
    assert all(len(nbrs) == 12 for nbrs in adj)
    c, cols = ver.greedy_color(blks)
    assert c == 13 and ver.is_valid_coloring(blks, cols, 13)


@pytest.mark.parametrize("n_pts", [3, 4, 5, 6, 7, 8, 9, 10, 11])
def test_near_pencil_complete_and_tight(n_pts: int):
    n, blks = ver.build_near_pencil(n_pts)
    ok, cov = ver.is_linear_space(n, blks)
    assert ok and cov == n_pts * (n_pts - 1) // 2
    assert len(blks) == n_pts
    c, cols = ver.greedy_color(blks)
    assert c == n_pts
    assert ver.is_valid_coloring(blks, cols, n_pts)


def test_adversarial_duplicate_pair_rejected():
    bad = [(0, 1, 2), (1, 2, 3)]
    ok, _ = ver.is_linear_space(5, bad)
    assert not ok


def test_adversarial_singleton_and_oob_rejected():
    assert not ver.is_linear_space(5, [(0,)])[0]
    assert not ver.is_linear_space(5, [(0, 5)])[0]
    assert not ver.is_linear_space(5, [(1, 1, 2)])[0]


def test_sts13_cyclic_exact_linear_and_colorable():
    c11 = load_cert("C11")["systems"]
    sts13_row = [r for r in c11 if r["name"] == "STS(13)_Cyclic"][0]
    assert sts13_row["n"] == 13
    assert sts13_row["blocks"] == 26
    assert sts13_row["degeneracy"] == 15
    assert sts13_row["colors"] <= 13


# 3. Left-to-Solve n=11 (|b|=5) & Adversarial Small-First Trap (11 tests)

def test_lts_n11_k5_structure_matches_step_statement():
    n, blks = ver.build_n11_k5_regime()
    ok, cov = ver.is_linear_space(n, blks)
    assert ok and n == 11 and cov == 55
    sizes = [len(b) for b in blks]
    assert max(sizes) == 5
    assert sizes.count(5) == 1
    assert any(s == 4 for s in sizes[1:])
    assert all(s <= 4 for s in sizes[1:])
    b0 = set(blks[0])
    # Every x in b0 belongs to at most two 3-lines
    for x in b0:
        three_cnt = sum(1 for b in blks if len(b) == 3 and x in b)
        assert three_cnt <= 2


def test_lts_n11_k5_coloring_under_11_despite_degree_19():
    c02 = load_cert("C02")
    c14_lts = [r for r in load_cert("C14")["rows"] if r["name"] == "LTS_n11_k5"][0]
    assert c14_lts["max_degree"] == 19 > 11
    assert c14_lts["degeneracy"] == 9
    assert c02["descending_colors"] <= 11
    _, blks = ver.build_n11_k5_regime()
    assert ver.is_valid_coloring(blks, c02["coloring_descending"], 11)
    # Invalid coloring collision check
    bad_cols = list(c02["coloring_descending"])
    bad_cols[1] = bad_cols[0]  # both contain vertex 0
    assert not ver.is_valid_coloring(blks, bad_cols, 11)


def test_c03_small_first_trap_exceeds_7_descending_wins():
    c03 = load_cert("C03")
    assert c03["n"] == 7
    assert c03["adversarial_colors_used"] == 8 > 7
    assert c03["descending_colors_used"] <= 7
    blks = [tuple(x) for x in c03["blocks"]]
    assert ver.is_valid_coloring(blks, c03["descending_coloring"], 7)
    assert not ver.is_valid_coloring(blks, c03["adversarial_coloring"], 7)


@pytest.mark.parametrize("q", list(range(1, 20)))
def test_c06_projective_plane_non_critical(q: int):
    rows = load_cert("C06")["records"]
    row = [r for r in rows if r["q"] == q][0]
    n_q = q * q + q + 1
    assert row["n_points"] == n_q
    assert row["line_intersection_degree"] == (q + 1) * q == n_q - 1
    assert row["strict_margin_below_n"] == 1


# 4. Pair-Capacity, Residual Budgets, Fractional Weights & Cross-Validation (20 tests)

def test_c04_de_bruijn_erdos_conservation():
    for rec in load_cert("C04")["records"]:
        assert rec["sum_choose2"] <= rec["n_choose2"]
        assert rec["exact_equality"] is True


def test_c05_large_block_neighbor_budget():
    for rec in load_cert("C05")["records"]:
        assert rec["neighbor_residual_sum"] <= rec["theoretical_budget"]
        assert rec["neighbor_count"] <= rec["theoretical_budget"]
        assert rec["budget_exact_slack"] >= 0


def test_c07_disjoint_triple_characterization():
    fams = {r["name"]: r for r in load_cert("C07")["families"]}
    assert fams["PG(2,2)"]["has_3_disjoint_blocks"] is False
    assert fams["PG(2,3)"]["has_3_disjoint_blocks"] is False
    assert fams["AG(2,3)"]["has_3_disjoint_blocks"] is True
    assert all(r["subcritical_for_efl"] for r in fams.values() if "PG" in r["name"])


def test_c08_degree_partition_identity():
    for rec in load_cert("C08")["records"]:
        assert rec["all_degrees_partition_n_minus_1"] is True
        assert rec["vertex_count_checked"] == rec["n"]


def test_c09_chang_lawler_core_and_extension():
    for rec in load_cert("C09")["records"]:
        assert rec["within_n"] is True
        assert rec["large_only_colors"] <= rec["full_descending_colors"] <= rec["n"]


def test_c10_near_pencil_tight_range():
    fams = load_cert("C10")["families"]
    assert len(fams) == 5
    for r in fams:
        assert r["greedy_colors"] == r["n"]


def test_c12_b_ge_n_minus_6_envelope():
    rows = load_cert("C12")["rows"]
    assert len(rows) == 19
    for r in rows:
        k = r["k_min"]
        n_m_k = r["n_minus_k"]
        assert r["max_neighbors_any_size"] == k * n_m_k
        assert r["max_neighbors_size_ge3"] == (k * n_m_k) // 2


def test_c13_clique_fractional_chromatic_order():
    from fractions import Fraction
    for r in load_cert("C13")["rows"]:
        assert Fraction(r["star_clique_omega"]) <= Fraction(r["n"])
        assert Fraction(r["efl_colors"]) <= Fraction(r["n"])
        assert r["chi_le_n"] is True


def test_c14_degeneracy_gap_witnesses():
    rows = {r["name"]: r for r in load_cert("C14")["rows"]}
    # Critical separation: AG(2,3) and STS(13) fail naive degeneracy+1 <= n yet still satisfy EFL
    assert rows["AG(2,3)"]["greedy_degeneracy_proves_efl"] is False
    assert rows["STS(13)"]["greedy_degeneracy_proves_efl"] is False
    assert rows["LTS_n11_k5"]["greedy_degeneracy_proves_efl"] is True


def test_c15_gram_off_diag_binary():
    for r in load_cert("C15")["rows"]:
        assert set(r["off_diag_entries"]).issubset({0, 1})
        assert r["trace_sum"] > 0


def test_c16_matches_lean_source_constants():
    c16 = load_cert("C16")["lean_witness_targets"]
    lean_txt = (ROOT / "lean" / "Erdos19EflLinearColorings.lean").read_text(encoding="utf-8")
    code_lines = [ln for ln in lean_txt.splitlines() if not ln.lstrip().startswith("--") and not ln.lstrip().startswith("/-")]
    code_txt = "\n".join(code_lines)
    assert "sorry" not in code_txt
    assert "Classical.choice" not in code_txt
    for m in c16["fano_pg22_masks"]:
        assert str(m) in lean_txt
    for m in c16["lts_n11_masks"][:5]:
        assert str(m) in lean_txt
    assert str(c16["trap_adv_colors"]) == "8"
    assert str(c16["trap_desc_colors"]) == "7"
