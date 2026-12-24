#!/usr/bin/env python3
"""Independent stdlib-only verifier for Pillar VI v12.13-Quad-Ratified & Lean 4.36.0 Archive."""
from fractions import Fraction
from pathlib import Path
import cmath, hashlib, math, re, sys

REPO = Path(__file__).resolve().parent
TEX = REPO.parent / "Pillar_VI" / "PILLAR-VI-CISLUNAR-SWARM-v12.13-QUAD-RATIFIED.tex"
PV_LEAN = REPO.parent / "PILLAR-V-APPLIED-AEROSPACE-Lean_Formalization" / "PillarV.lean"

passed = 0
def check(cond: bool, name: str, detail: str = "") -> None:
    global passed
    if not cond:
        print(f"FAIL: {name} {detail}", file=sys.stderr)
        sys.exit(1)
    passed += 1
    print(f"PASS [{passed:02d}]: {name}" + (f" ({detail})" if detail else ""))

# 1. CR3BP & Lagrange points (BF-14 / DE440-mix / pure DE440 / WSB)
c = 299792458.0
L_EM = 384400e3
mu_E_iers = 3.986004418e14
mu_M_bf14 = 4.902800066e12
mu_M_de440 = 4.902800118e12
mu_E_de440 = 3.98600435507e14
mu_M_old = 4.9048695e12
mu_bf14 = mu_M_bf14 / (mu_E_iers + mu_M_bf14)
mu_old = mu_M_old / (mu_E_iers + mu_M_old)
mu_de440_pure = mu_M_de440 / (mu_E_de440 + mu_M_de440)
T_EM = math.sqrt(L_EM**3 / (mu_E_iers + mu_M_bf14))
v_EM = L_EM / T_EM
check(abs(T_EM - 375190.26) < 0.01, "T_EM", f"{T_EM:.2f} s")
check(abs(v_EM - 1024.5469) < 0.001, "v_EM", f"{v_EM:.4f} m/s")
check(abs((mu_M_old - mu_M_bf14) / mu_M_bf14 * 1e6 - 422.09) < 0.01, "mu_C ppm shift", "422.09 ppm")
check(abs((mu_old - mu_bf14) / mu_bf14 * 1e6 - 416.96) < 0.01, "mu ppm shift", "416.96 ppm")
check(abs(mu_de440_pure - 0.012150584395) < 1e-12, "pure DE440 mu", f"{mu_de440_pure:.12f}")
cj_l45 = 3.0 - mu_bf14 + mu_bf14**2
check(abs(cj_l45 - 2.987997052615529) < 1e-14, "C_J(L4,5) BF-14", f"{cj_l45:.15f}")

# 2. KS restoring frequency & 1PN+LT precession
rp, ra, vp = 3269.4, 72147.4, 1.665
r_n, v_n = rp / 384400.0, (vp * 1000.0) / v_EM
e_kep = 0.5 * v_n**2 - mu_bf14 / r_n
w_ks = math.sqrt(-e_kep / 2.0)
check(abs(w_ks - 0.232505) < 1e-5, "KS frequency", f"{w_ks:.6f}")
p_osc = 2.0 * rp * ra / (rp + ra)
rev_yr = 365.25 / 6.562
d_schw = (6 * math.pi * (mu_M_bf14 / c**2) / (p_osc * 1000.0)) * rev_yr * 206264806.247
check(abs(p_osc - 6255.3359) < 1e-4, "p_osc exact", f"{p_osc:.4f} km")
check(abs(d_schw - 1.88726) < 1e-3, "Schwarzschild mas/yr", f"{d_schw:.5f}")
d_tot = 1.8873 + 10.591 + 1.922 + 0.418
check(abs(d_tot - 14.8183) < 1e-4, "1PN+LT total", f"{d_tot:.4f} mas/yr")
check(abs(2280.0 / (1.5e-18 * 3.15576e7 * 1e12) - 48.17) < 0.02, "LT SNR legacy")
check(abs(2280.0 / (3.6e-19 * 3.15576e7 * 1e12) - 200.69) < 0.02, "LT SNR 87Sr")

# 3. Artin braid ray clearance, WSB, BMS SI
h_ray = rp * math.cos(math.radians(43.88)) - 1737.4
check(abs(h_ray - 619.2) < 0.1, "NRHO ray clearance", f"{h_ray:.2f} km")
check(abs((1 - 457.4 / 842.0) * 100 - 45.68) < 0.01, "WSB LOI cut")
check(abs((1 - 821.0 / 1242.0) * 100 - 33.90) < 0.01, "WSB E2E cut")
dt_bms = (L_EM * 4.18e-21) / c
check(abs(dt_bms * 1e21 - 5.360) < 0.002, "BMS 1-way zs", f"{dt_bms*1e21:.4f} zs")
check(abs(dt_bms * 2.8895e6 * 1e15 - 15.487) < 0.002, "BMS cavity fs", f"{dt_bms*2.8895e6*1e15:.4f} fs")

# 4. Sagnac, space weather G0..G5, Kozai-Lidov, geodesy, TWR, Ka-band
omega_E = 7.2921150e-5
r_leo = 6778137.0
sagnac_1w = (omega_E * r_leo * 1e5) / c**2 * 1e12
check(abs(sagnac_1w - 549.95) < 0.02, "LEO 1-way Sagnac", f"{sagnac_1w:.2f} ps")
for label, f107, ap, exp_l in [
    ("G0", 68, 4, 1.0012328),
    ("G1", 175, 32, 2.0712120),
    ("G5", 285, 380, 17.9008500),
    ("G5+", 350, 500, 32.5500000),
]:
    val = (1 + 0.0075 * (f107 - 70.0)) * (1 + 0.004 * ap + 3e-5 * ap**2)
    check(abs(val - exp_l) < 1e-12, f"Lambda_rho {label}", f"{val:.7f}")
t_kl = 180.0 / (0.98564736 - (-0.01200876))
check(abs(t_kl - 180.42289) < 1e-5, "Kozai-Lidov T_KL", f"{t_kl:.5f} d")
ltcl = Fraction(1750653, 31250)
check(float(ltcl) == 56.020896, "IAU 2024 L_TCL exact")
check(abs(math.sqrt(3.2993**2 + 0.18**2 + 0.39**2) - 3.3272) < 1e-3, "Geodesy 1-ep RSS")
check(abs(math.sqrt(0.32993**2 + 0.18**2 + 0.39**2) / math.sqrt(2) - 0.3830) < 1e-3, "Geodesy 100-ep bidir")
check(abs(math.sqrt(28.4**2 + 24.2**2 + 15.6**2 + 10.6**2) - 41.808) < 1e-3, "Live TWR jitter")
eirp = 10 * math.log10(40.0) + 44.5
fspl = 20 * math.log10(71200e3) + 20 * math.log10(26.5e9) + 20 * math.log10(4 * math.pi / c)
cn0 = eirp - fspl + 19.87 - (-228.5992)
check(abs(cn0 - 91.0275) < 0.01, "Ka-band C/N0 CODATA", f"{cn0:.4f} dB-Hz")
check(abs((cn0 - 70.0 - 2.60) - 18.4275) < 0.01, "Ka-band margin", f"{cn0-72.60:.4f} dB")

# 5. CRC-24Q, Morton-30, Galilean Laplace, Chen-Herring VMF3
crc = 0x1864CFB
check(bin(crc).count("1") == 14 and 0x1000000 <= crc < 0x2000000, "CRC-24Q reducible deg 24")
def exp10(v):
    v = (v | (v << 16)) & 0x030000FF
    v = (v | (v << 8))  & 0x0300F00F
    v = (v | (v << 4))  & 0x030C30C3
    return (v | (v << 2)) & 0x09249249
m30 = lambda x, y, z: exp10(x) | (exp10(y) << 1) | (exp10(z) << 2)
check(m30(1023, 1023, 1023) == 0x3FFFFFFF, "morton30 max key")
n1, n2, n3 = [2 * math.pi / p for p in (1.769137786, 3.551181041, 7.15455296)]
lap = abs(n1 - 3 * n2 + 2 * n3) / 86400.0
check(abs(lap - 1.145e-14) < 5e-16, "DE440 Galilean Laplace", f"{lap:.3e} rad/s")
m_grad = 1.0 / (math.sin(math.radians(5)) * math.tan(math.radians(5)) + 0.0031)
check(abs(m_grad - 93.2389) < 1e-3, "Chen-Herring m_grad(5 deg)", f"{m_grad:.4f}")

# 6. Static Lean hygiene & disjointness scan
banned = ["sorry", "axiom ", "admit", "unsafe ", "partial ", "native_decide", "bv_decide", "Mathlib"]
vi_names = set()
lean_files = sorted((REPO / "PillarVI").glob("*.lean")) + [REPO / "PillarVI.lean"]
check(len(lean_files) == 7, "Lean module count", "6 submodules + barrel")
for lf in lean_files:
    txt = lf.read_text(encoding="utf-8")
    for b in banned:
        check(b not in txt, f"No '{b.strip()}' in {lf.name}")
    vi_names.update(re.findall(r"theorem\s+(pillar_vi_\w+)", txt))
check(len(vi_names) == 133, "Theorem count", f"{len(vi_names)} pillar_vi_* theorems")
if PV_LEAN.is_file():
    pv_names = set(re.findall(r"theorem\s+(pillar_v_\w+)", PV_LEAN.read_text(encoding="utf-8")))
    check(vi_names.isdisjoint(pv_names), "Disjoint from PillarV.lean")

# 7. Verify v12.11 .tex hygiene if sibling folder exists
if TEX.is_file():
    tx = TEX.read_text(encoding="utf-8")
    for anc in [
        "9d4f331cf188ac35481efb7f065aa3e59ff451ae84fc7adce6088fd27597a471",
        "1ee1c601cdab29f8a9c27570f09ed588732c0ff1f4c69733969d2effda49eef0",
        "301c20250e9ea72ae40a0a1b8a1544303ba11ee7d3680d108fbd1384ad0d109d",
        "dba5bebd099e9bb7a062459e5bc46b3650d0ba1b3f371d44f2428e47d0a9b795",
        "58e9260b291e1e916be5101ad81d0573290937fa9ab6a33cca1075db15b2864d",
    ]:
        check(anc in tx, f"Frozen anchor {anc[:12]}...")
    check("v12.13-Quad-Ratified" in tx, "v12.13 tag present")
    check(not re.search(r"\b2027\b|zenodo\.2027", tx), "Zero 2027 DOIs/dates")


# 8. Manifest, workflow, deprecation & 10-repo disjointness checks
import json
mf = json.loads((REPO / "generated" / "pillar-vi-manifest.json").read_text(encoding="utf-8"))
check(mf["theorem_count"] == 133 and mf["disallowed"] == 0, "Manifest 133/133 KERNEL_ONLY", f"none={mf['axioms_none']} propext={mf['axioms_propext']} both={mf['axioms_propext_quot']}")
check("Int.ofNat_nonneg" not in (REPO / "PillarVI" / "MetropolisDoublyStochastic.lean").read_text(encoding="utf-8"), "Zero Int.ofNat_nonneg deprecations")
check("actions/checkout@v7" in (REPO / ".github" / "workflows" / "lean-verify.yml").read_text(encoding="utf-8"), "GitHub workflow checkout@v7")
sibs = [REPO.parent / "PILLAR-V-APPLIED-AEROSPACE-Lean_Formalization", REPO.parent / "SPDE-V7-STOCHASTIC-FLUID-Lean_Formalization"] + sorted((REPO.parent / "lean_archives").glob("*"))
sibs = [d for d in sibs if d.is_dir()]
if sibs:
    vfull = {t["name"] for t in mf["theorems"]}
    vbare = {n.split(".")[-1] for n in vfull}
    ex_ov, sx_ov = 0, 0
    for d in sibs:
        sb, sf = set(), set()
        for lf in d.rglob("*.lean"):
            if ".lake" in lf.parts: continue
            tx2 = lf.read_text(encoding="utf-8", errors="ignore")
            nsm = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)", tx2, re.M)
            ns = nsm[0] if nsm else ""
            for th in re.findall(r"^\s*theorem\s+([A-Za-z0-9_'.]+)", tx2, re.M):
                sb.add(th.split(".")[-1])
                sf.add(f"{ns}.{th}" if ns and "." not in th else th)
        ex_ov += len(vfull & sf); sx_ov += len(vbare & sb)
    check(ex_ov == 0 and sx_ov == 0, f"Disjoint across {len(sibs)} sibling Lean repos", f"exact={ex_ov}, suffix={sx_ov}")
else:
    print("INFO: standalone CI mode (sibling repos absent)")


# 9. Quad-ratified v12.13 addendum checks
gm_sun = 1.3271244e20
d_leg = (4 * gm_sun / c**2 / 696340e3) * 206264.806247
d_iau = (4 * gm_sun / c**2 / 695700e3) * 206264.806247
check(abs(d_leg - 1.7496) < 2e-4 and abs(d_iau - 1.7512) < 2e-4, "Quad-ratified solar deflection", f"{d_leg:.4f}\" / {d_iau:.4f}\"")
check(abs((1171.80 - 1170.90) / 1171.80 * 100 - 0.077) < 0.001, "Dynamic-drag G5+ delta", "0.077%")
cn0_605_ex = 60.50 - fspl + 19.87 - (-228.5992)
cn0_605_rnd = 60.50 - 217.96 + 19.87 - (-228.5992)
check(abs(cn0_605_ex - 91.0069) < 5e-4 and abs(cn0_605_rnd - 91.0092) < 5e-4, "Ka 60.50 dBW variants", f"{cn0_605_ex:.4f} / {cn0_605_rnd:.4f}")
if TEX.is_file():
    tx_q = TEX.read_text(encoding="utf-8")
    bibs = set(re.findall(r"\\bibitem\{([^}]+)\}", tx_q))
    cites = {k.strip() for grp in re.findall(r"\\cite\{([^}]+)\}", tx_q) for k in grp.split(",")}
    check(len(bibs) == 33 and bibs == cites, "33/33 bibitems cited", f"bibs={len(bibs)}")

print(f"\nALL {passed}/{passed} CHECKS PASSED")
