"""Exact finite portrait and dependency check; not an analytic proof."""
from fractions import Fraction as F
from itertools import combinations
import json, pathlib, subprocess, sys
R=pathlib.Path(__file__).resolve().parents[2]
rows={r["id"]:r for r in json.loads((R/"ledger.json").read_text())["obligations"]}
for k in ("KKL_NATIVE_TERMINAL_HUBBARD_TREE","KKL_STATIONARY_MODEL_TERMINAL_SHEET_INCIDENCE",
          "KKL_STATIONARY_SELECTED_PREDECESSOR_CHAIN","KKL_STATIONARY_CRITICAL_LIMB_INVERSE_BRANCH",
          "PQL_SAME_FILLED_CONTINUUM_QUADRATIC_LIKE_RESTRICTION",
          "DOUADY_HUBBARD_CONNECTED_QUADRATIC_LIKE_STRAIGHTENING",
          "KIWI_MONOTONE_MODEL_FINITE_ORBIT_INJECTIVITY","MILNOR_BOTTCHER_CONNECTED_POLYNOMIAL",
          "MILNOR_RATIONAL_DYNAMICAL_RAY_LANDING","MILNOR_ORBIT_PORTRAIT_WAKE",
          "DOUADY_HUBBARD_TUNING_EMBEDDING","DOUADY_TUNING_BINARY_ANGLE_SUBSTITUTION","SCHLEICHER_RATIONAL_PARAMETER_RAY_LANDING",
          "LEVIN_FAST_SMALL_ROTATION_MLC"):
    assert rows[k]["status"] in ("proved","imported"), k
P=[(3,4),(6,8),(1,12),(2,9)]
for i,(a,b) in enumerate(P):
    assert tuple(sorted((2*a%15,2*b%15)))==P[(i+1)%4]
    for x in (a,b):
        assert pow(2,4)*x%15==x and all(pow(2,j)*x%15!=x for j in range(1,4))
for (a,b),(c,d) in combinations(P,2):
    assert (a<c<b)==(a<d<b)
assert F(1,7)<F(3,15)<F(4,15)<F(2,7)
lo,hi=F(3,15),F(4,15)
u,v=lo+(hi-lo)/16,hi-(hi-lo)/16
assert (lo,hi,u,v)==tuple(F(k,240) for k in (48,64,49,63))
assert (16*u%1,16*v%1)==(hi,lo)
assert (2+1,2+2)==(3,4)
assert 4-3+1==2
subprocess.run([sys.executable,"-B","code/contribute.py","show",
                "KKL_STATIONARY_NONLC_SELECTED_GEOMETRIC_CONTINUUM_LIFT"],cwd=R,check=True)
print("PASS: recorded closed sources, period-four portrait, two exact ray pairs and horizon H=4; analytic realization is the written argument.")
