# Autonomous Cislunar Astrodynamics, Swarm Navigation, Chronometric Geodesy, and Verified Flight Systems (Version 12.13, `v12.13-Quad-Ratified`) — Lean 4.36.0 Archive

- **Preprint DOI (Live, 2026-12-24):** `https://doi.org/10.5281/zenodo.25538598` (`v12.13-Quad-Ratified`, seal `SEAL_REG_TMD13_PILLAR_VI_CISLUNAR_SWARM_8C8098BA41D5`, token `tmd13-ivc:3032094eae1b6771a7d16a6fdf8a971352d106cff58008750e460a65d69b9f64`, manifest SHA-256 `df5e366b881bb86a121999db93ea795aa2505f6a89fe16e8e4a9984b72cdad7c`, artifact SHA-256 `14811ae154e1f8790ce2d18cad6e958f85f4bc4baa1de8ed14e04ff8c44b4cad`)
- **Software DOI (Live, 2026-12-24):** `https://doi.org/10.5281/zenodo.25599114` (`v12.13.0`) | **Lean DOI:** `null` (pending Zenodo deposit of this archive) | **TMD-Hash v13.0 Spec:** `https://doi.org/10.5281/zenodo.25446698` (preprint-only)
- **Kernel Audit:** **`133/133` `KERNEL_ONLY`** in `PillarVI.*` (`86` `none`, `10` `propext`, `37` `propext+Quot.sound`; `0` `sorryAx`/`Classical.choice`/`ofReduceBool`/`native_decide`/`bv_decide`; `0` warnings), **plus** standalone universal companion module **`PillarVIExt.lean`** (**`28/28` `KERNEL_ONLY`**: `0` `none`, `16` `propext`, `12` `propext+Quot.sound`, `0` warnings); both replayed via `lake env leanchecker`.
- **PillarVI.lean SHA-256:** `138d7977e2d7bb3ed357246251a27e42446455060eb1419f4fedfc12937ac5be` (frozen to match live Preprint `25538598`) | **PillarVIExt.lean SHA-256:** `4244bf6d27ea0be90edfb73402721f044525960808013dcff5c985d28c289397`
- **Disjointness:** Flat prefixes `PillarVI.pillar_vi_f{1..6}_*` and `PillarVIExt.pillar_vi_ext_*` (`0` exact / `0` suffix overlap across 11 sibling Lean archives: `PILLAR-V-APPLIED-AEROSPACE-Lean_Formalization`, `SPDE-V7-STOCHASTIC-FLUID-Lean_Formalization`, `applied-hodge-vol1`, `applied-hodge-vol2`, `applied-hodge-vol3`, `applied-hodge-vol4`, `automata-vol11`, `finite-dim-v11`, `hodge-vol2`, `hodge-vol3`, `hodge-vol4`).
- **Supersedes:** Pillar VI v11.0 (`10.5281/zenodo.23284416` / SW `10.5281/zenodo.23297029`) and v10.0 (`10.5281/zenodo.23227003` / SW `10.5281/zenodo.23228645`). Software DOI `10.5281/zenodo.25599114` belongs exclusively to Pillar VI v12.13.
- **CI Workflow:** `.github/workflows/lean-verify.yml` (`actions/checkout@v7`).

## Formalized Architecture (`133/133` `PillarVI.*` + `28/28` `PillarVIExt.*`, `KERNEL_ONLY`)

- **Module `f1` (`PillarVI/LagrangeEulerQuintic.lean`):** Lagrange `L4`/`L5` Jacobi Identities, `L1`-`L3` Euler Quintic Brackets & `D106` `mu` Splits (**23**, `19/0/4`)
- **Module `f2` (`PillarVI/JacobiCR3BP.lean`):** Jacobi/Hill CR3BP, 4D KS Spinor Gram, LRL Casimir, `BF-14`/`MBF20` & WSB Cuts (**22**, `9/1/12`)
- **Module `f3` (`PillarVI/MetropolisDoublyStochastic.lean`):** Metropolis-Hastings Doubly Stochastic Swarms, Laplacian PSD, CI Loewner & Anti-Zeno `B_n`-DFA (**19**, `10/2/7`)
- **Module `f4` (`PillarVI/SagnacSplitTimeSI.lean`):** One-/Two-Way Sagnac, Split-Time Two-Sum, IAU 2024 `L_TCL`, BMS `zs -> fs`, 1PN+LT & Chronometric Geodesy (**25**, `21/0/4`)
- **Module `f5` (`PillarVI/SpaceWeatherBounds.lean`):** Space-Weather `G0`-`G5+` `Lambda_rho` Bounds, Dynamic Drag, `S_4` Cap & CRPA Margins (**18**, `12/1/5`)
- **Module `f6` (`PillarVI/ArtinP4RelayCrc.lean`):** Pure Artin `P_4`/`P_6`, Universal `B_4` Burau, Ka-Band Friis, CRC-24Q, Universal `morton30` & 64B WGSL ABI (**26**, `15/6/5`)
- **Companion Module (`PillarVIExt.lean`):** Universal `B_4` det/inverses + Squier unitarity over any `CRing` with `s*s_bar = 1` (12), universal `CRC-24Q` `GF(2)[x]` odd/single-bit/burst `<= 24` detection (3), general `d`-regular MH + `n x n` `W^2` doubly stochastic closure (6), universal rational `L1`-`L3` Euler quintic monotonicity & uniqueness (6), and space-weather supermodularity (1) (**28**, `0/16/12`)

## Scope Matrix: What IS vs. Is NOT Kernel-Proved (`LEAN-SCOPE-01`)

- **Kernel-Proved Here (`133/133` `PillarVI.*` + `28/28` `PillarVIExt.*`):** All finite `Int`/`Nat`/rational, matrix, dimensional, modular, combinatorial, bitwise, coding-theoretic, universal `B_4`/Squier, `d`-regular MH/`W^2`, rational quintic uniqueness, and supermodularity theorems (excluding auto-generated `._proof_*` / `mk.injEq` boilerplate).
- **Disjoint Companion Lean (`0` exact / `0` suffix overlap):** `PillarV.*` + `PillarVPocklington.*` (`10.5281/zenodo.25573902`, `137/137` + deterministic Pocklington cert for `p_106 = 2^106 - 117` & `x^2 + 1` irreducibility); `SpdeV7.*` (`10.5281/zenodo.25537226`, `130/130`); `FiniteDimV11.*` (`10.5281/zenodo.25523357`, `100/100`); `AutomataVol11.*` (`10.5281/zenodo.25494586`, `72/72`); Applied Purist Vol. V Lean (`10.5281/zenodo.24526251`, `137/137`) & Vol. IV Lean (`10.5281/zenodo.24535077`); `AppliedHodgeVol4.*` (`10.5281/zenodo.25377586`) & `HodgeVol4.*` (`10.5281/zenodo.25158601`); plus `applied-hodge-vol1..3` & `hodge-vol2..3` (`0` overlaps).
- **NOT Kernel-Proved (Out of Lean Scope by Design — Runtime-Only):** `f1` transcendental Newton; `f2` continuous ODEs & JPL DE440 propagation; `f3` asymptotic Fiedler spectra; `f4` IEEE-754 floating-point rounding; `f5` NRLMSISE fit & transcendental `exp`; `f6` W3C WebGPU hardware FTZ; TMD-Hash v13.0 cryptographic hardness (preprint-only, `10.5281/zenodo.25446698`).

**Integrity & Policy:** `SHA256SUMS` (FIPS 180-4, Unix LF) authoritative; `pillar-vi-v12.13-registry-seal.json` (`BDS-TMD13-REGISTRY-SEAL-V13.5`, file SHA-256 `31f92e17adfdd5a575a7b4bf7c7088f4ee467edaaf70aa4e8535d85b0190a49e`) holds live TMD-13 seal `SEAL_REG_TMD13_PILLAR_VI_CISLUNAR_SWARM_8C8098BA41D5` (`sealDigestSha256`: `8c8098ba41d5c229c345c1b254a8395e97cbffd55c4cc4c831cbf5a8459d4060`; zero 2027/unreleased DOIs). `BDS-POLICY-NO-LEAN-OR-RAW-PYTHON-IN-PAPERS-2026-12-15 | ZERO_PRIZE_OR_CLAY_INSTITUTE_AFFILIATION | ZERO_2027_DOIS`.

## Build & Verify

```bash
sha256sum -c SHA256SUMS
lake build && lake build PillarVIExt && lake exe pillar_vi_audit && lake env leanchecker -v PillarVI && lake env leanchecker -v PillarVIExt && python3 verify_pillar_vi.py
```
# PILLAR-VI-CISLUNAR-SWARM-Lean_Formalization
