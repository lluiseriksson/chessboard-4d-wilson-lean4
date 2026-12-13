"""Small instances and deliberate faults in the independent calculations."""
from fractions import Fraction as Q
from pathlib import Path

import pytest

from verify import verify_zero_float as v


def test_syntax_audit():
    assert v.audit(Path(v.__file__).read_text(encoding="utf-8")) == (0, 0, 0)
    assert v.audit("x=1.5+3j\nx/=2\ny=x/3\nz=float(2)+complex(3)") == (2, 2, 2)
    assert v.audit("x=Fraction.from_float(u)") == (0, 0, 1)


def test_reflection_form_is_signed_and_degenerate():
    gram = v.product_form()
    assert gram == (Q(43, 36), Q(-1, 4), 0, Q(-1, 4), Q(9, 2), 0, 0, 0, 0)
    assert gram[0]*gram[4] > gram[1]**2


@pytest.mark.parametrize("L", [1, 2, 3, 5])
def test_mirrors(L):
    N = 2*L
    for m in range(L):
        for t in range(N):
            u = v.cell(t, m, N)
            assert v.cell(u, m, N) == t
            assert (m <= t < m+L) != (m <= u < m+L)
            assert (u+1)%N == (2*m-t)%N
            assert u%2 != t%2


@pytest.mark.parametrize("L,strict,zeros", [(1, 6, 7), (2, 78, 175), (3, 726, 3367)])
def test_cycles(L, strict, zeros):
    assert v.cycles(L) == (4**(2*L), strict, zeros)
    assert v.boundary_cells(L) == 4**(2*L)


def test_site_in_place_of_cell_fails(monkeypatch):
    monkeypatch.setattr(v, "cell", lambda t, m, N: (2*m-t)%N)
    with pytest.raises(AssertionError, match="shared endpoint"):
        v.boundary_cells(2)


@pytest.mark.parametrize("L", [1, 2])
def test_all_plaquette_words(L):
    assert v.geometry(L) == (4*L*6*(2*L)**4, 4*L*6*(2*L)**3)


def test_missing_link_reversal_fails(monkeypatch):
    monkeypatch.setattr(v, "inverse", lambda w: w)
    with pytest.raises(AssertionError, match="reflected holonomy"):
        v.geometry(1)


def test_noncommuting_words():
    assert v.join((1, 2), (-2, -1)) == ()
    assert v.join((1, 2), (-1, -2)) != ()
    assert v.trace_key((7, 2, 3, -7)) == v.trace_key((-2, -3))
    assert v.trace_key((1, 2, 3)) != v.trace_key((3, 2, 1))
    v.cube_words()
    v.check_trace_algebra()


@pytest.mark.parametrize("L,seeds", [(1, 4), (2, 52), (3, 260)])
def test_iterated_spread(L, seeds):
    assert v.four_steps(L) == seeds


def test_seed_on_four_torus():
    S = {(3, 0, 1, 2)}
    for k, t in enumerate(next(iter(S))):
        S = v.spread(S, k, t, (0, 1), 4)
    assert S == {(i, j, k, m) for i in range(4) for j in range(4)
                 for k in (1, 3) for m in (0, 2)}
    assert v.spread(S, 2, 0, (0, 1), 4) == set()


@pytest.mark.parametrize("L", [1, 2, 3, 4])
def test_counts_and_axial_order(L):
    assert v.blocks_and_cubes(L) == (4 if L == 1 else 16)


@pytest.mark.parametrize("L", [1, 2, 3, 10**8])
def test_radius_floor(L):
    assert v.check_constants(L) == Q(L**4, 768*L**4+8)
    assert v.check_constants(L, True) == Q((2*L)**4, 192*(2*L)**4+32)
    assert (v.check_constants(L) == Q(1, 776)) == (L == 1)


def test_threshold_examples():
    assert list(v.examples()) == [(2006, 8258529, 757170), (1078, 1910152, 189292)]
    assert v.thresholds(3, Q(1, 12))[1][0] > 4*v.thresholds(3, Q(1, 12), True)[1][1]
    assert 384*3*12**2 == 165888
    assert (Q(32, 3)*Q(1, 12))**2*Q(1, 2) == Q(32, 81)


@pytest.mark.parametrize("n", [1, 2, 3, 5, 23])
def test_threshold_monotonicity(n):
    rows = [v.thresholds(n, Q(1, d)) for d in (1, 2, 3, 5)]
    for (m, f, b), (m2, f2, b2) in zip(rows, rows[1:]):
        assert m < m2 and f[1] < f2[0] and b[1] < b2[0]


def test_log_tail_and_exact_powers():
    assert v.log_bounds(1) == (0, 0)
    lo, hi = v.log_bounds(2)
    assert Q(693147180559945, 10**15) < lo < hi < Q(693147180559946, 10**15)
    assert v.log_bounds(2**9) == (9*lo, 9*hi)
    x, y = v.log_bounds(96, 7)
    a, b = v.log_bounds(96, 16)
    assert x < a < b < y
    with pytest.raises(AssertionError, match="unresolved"):
        v.integer_part((Q(7, 8), Q(9, 8)))


@pytest.mark.parametrize("bad", [0, -1, True, "2", None])
def test_domain_guards(bad):
    with pytest.raises(AssertionError):
        v.check_constants(bad)
    with pytest.raises(AssertionError):
        v.thresholds(2, bad)


def test_strict_witness_gap():
    assert v.selection_check() == [0, 3, 39]


def test_lean_comment_stripping():
    from verify import check_package as c
    text = "a /- x /- sorry -/ y -/ b -- axiom\nimport M\n/-- doc -/ theorem t"
    assert c.strip_comments(text) == "a  b \nimport M\n theorem t"
    with pytest.raises(ValueError, match="unterminated"):
        c.strip_comments("/- open")


def test_shipped_lean_tree_is_import_closed():
    from verify import build_lean, check_package as c
    deps = build_lean.graph(c.LEAN)
    assert len(deps) == 120 and len(deps[c.ENTRY]) == 16
    assert all((c.LEAN / c.module_path(m)).is_file() for m in deps)
    order = {}
    def depth(m):
        if m not in order:
            order[m] = 1 + max(map(depth, deps[m]), default=0)
        return order[m]
    assert depth(c.ENTRY) > 1
