# Verification Record and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof entry point](../Solution.lean) · [Proof guide](Proof.md) ·
[Clean start log](verification/clean-fixed156.log) ·
[Parallel completion & comparator log](verification/parallel-fixed156.log) ·
[Static & header audit log](verification/audit-fixed156.log) ·
[Verso render log](verification/render-fixed156.log) ·
[Input manifest](verification/sources.sha256)

This document records the isolated x86-64 Linux verification run of all 156
public theorems and 2,740 Lean source files (executed on 2026-12-29 UTC inside
a 16-vCPU, 32-GiB cgroup container starting from an empty `.lake/build`
directory), together with the Verso rendering check and the offline static
contract, hygiene, and SHA-256 manifest checks executed on this standalone
repository.

All **2,740 Lean source files** (`Challenge.lean`, `Solution.lean`,
`Axioms.lean`, `scripts/Interface.lean`, and all 2,736 modules in `Kondo/`),
all three toolchain/manifest pins (`lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`), [`comparator.json`](../comparator.json), and the five
verification/certificate scripts (`scripts/check.sh`, `scripts/compare.sh`,
`scripts/deps.py`, `scripts/honey_grid.py`, `scripts/Interface.lean`) are
preserved **byte-for-byte identically** from the verified Linux snapshot.
Relative to the pre-release snapshot logged in `audit-fixed156.log`, this
standalone repository updates `LICENSE` to the verbatim official Apache-2.0
text (adding the standard trailing newline so its SHA-256 matches
`cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`), populates
the author/maintainer, companion-source (`relationship: "adapts"`), and
provenance fields in [`formalization.yaml`](../formalization.yaml), and adds
standalone documentation, [`CITATION.cff`](../CITATION.cff),
[`scripts/check.py`](../scripts/check.py), and
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml).

## Observed timings and resource usage

The x86-64 Linux verification started from an empty `.lake/build` directory
(reusing only the pinned Mathlib package dependencies) inside a cgroup
(`cpu.max = 1600000 100000`, `MemoryMax = 34,359,738,368` bytes = 32 GiB).
The first segment ([`clean-fixed156.log`](verification/clean-fixed156.log)) ran
with default single-worker concurrency (`KONDO_DEV_THREADS=1`) for `3,306 s`,
building 1,710 `Kondo/` modules before being cleanly interrupted at a module
boundary to utilize the available cores; after confirming unchanged source
SHA-256 digests and exact trace counts, the second segment
([`parallel-fixed156.log`](verification/parallel-fixed156.log)) resumed from
the top of `scripts/check.sh` and ran through `scripts/compare.sh` with
`KONDO_DEV_THREADS=12` and `KONDO_DEV_CONRON_JOBS=12` (keeping `weakLeanArgs = ["-j1"]`
per module) in `1,646 s`, building the remaining 1,026 modules and running the
full axiom, interface, and dual-kernel comparator checks.

| Stage | Outcome |
| --- | --- |
| Module import graph ([`scripts/deps.py`](../scripts/deps.py)) | 2,736 `Kondo/` modules, acyclic, 0 unreachable from `Solution`; `Challenge` imports only `Mathlib` |
| Independent `Challenge` build | Built with expected `sorry` warnings exclusively at the 156 statement slots |
| `Solution` and all 2,736 `Kondo/` modules | 1,710 + 1,026 = 2,736 `Kondo/` modules plus `Solution` built with 0 warnings |
| Axiom check ([`Axioms.lean`](../Axioms.lean)) | All 337 queried declarations (all 156 public theorems plus 181 named model declarations) depend solely on subsets of `[propext, Classical.choice, Quot.sound]` (7 axiom-free, 5 using `propext`/`Quot.sound`, 325 using all three) |
| Full local declaration & interface audit ([`scripts/Interface.lean`](../scripts/Interface.lean)) | 2,737 `Solution` modules; **21,078 kernel declarations** audited (17,136 theorems, 3,438 definitions); exact theorem types match all 156 statement slots; all **181 named model declarations** (173 in `comparator.json` plus 8 type abbreviations) agree |
| Dual-kernel `lake comparator` ([`scripts/compare.sh`](../scripts/compare.sh)) | Inside `bubblewrap`, pinned `con-ron --verified` (SHA-256 `ef724495...`) accepted **84,168 exported declarations** and Lean 4.36.0's default kernel independently accepted `Solution` (`Your solution is okay!`) |
| Combined build & comparator run | Exit status `0` on completion; total active wall time `3,306 s + 1,646 s = 4,952 s` (`1 h 22 m 32 s`, excluding cache copy); peak cgroup RAM across both segments `16,884,117,504` bytes (`15.72 GiB`); single-process peak RSS `8,175,776 KiB` (`7.80 GiB`) |
| Local Verso render check ([`render-fixed156.log`](verification/render-fixed156.log)) | Built `Challenge:literate`, `core_notation_audit.lean`, `verso-html`, and `sanitize_bundle` against Verso `6674cf83...` across all 329 comparator entries (156,101 bytes of notation output; 7,304,947 bytes sanitized HTML) |

## Pinned environment and SHA-256 fingerprints

| Item | Checked value |
| --- | --- |
| Verification platform | x86-64 Linux, 16 vCPU, 32 GiB cgroup limit (`MemoryMax = 34359738368`) |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `con-ron` binary SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim official Apache-2.0, 11,358 bytes) |
| `lean-toolchain` SHA-256 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` SHA-256 | `1b5b25eb0c04df14fa086430111ff421bfa7cdc0d3fc6ce930187fccc9762535` |
| `lake-manifest.json` SHA-256 | `8e5f922695bd53cf1e1caba35c8f6bc3afa0506046926354d0e56fec93dac6e2` |
| `Challenge.lean` SHA-256 | `b573dafec2d7434fe2a3d2d9c063033a763d864bb9c45b2092083bbb542c20fa` |
| `Solution.lean` SHA-256 | `4cc8cc11aaf20f7a4adabf61e78004c3c7354135f7959b34966d0867e97810a0` |
| `Axioms.lean` SHA-256 | `1da0ce8c4339474c7815521d13ed3e2326af44c8155987647cc19c6b73007045` |
| `comparator.json` SHA-256 | `ab13a3d5c36990fcb295586cd4c7ca1cbfde1dee380f05b41d4637fe92aa2d42` |
| `Kondo/*.lean` sorted list SHA-256 | `2a9ced00c47d816dae6c2691b815c4f374ff478af31a0451ac34133f97a85a4f` |
| `Lean SHA256` (all 2,740 `.lean` files) | `7c11ef9bef9517ba9c59e08eeac5db8555e507b5c7f49a3efa9cff764158ff6b` |
| `Inputs SHA256` (2,753 verification inputs) | `149ffe0d9ed45f5ec58ac1d56fe055c10d191e6c3143b50397a15748adb883f2` |
| Lean source inventory | 2,740 files, 175,356 physical lines, 5,898,369 bytes; every file starts with `module`; longest file `Challenge.lean` at 992 lines |
| `Challenge.lean` | 992 physical lines, 101,294 bytes; sole import `public import Mathlib`; 156 `by sorry` slots |

Every Lean and toolchain file SHA-256 above matches the pre-build digest header
recorded in [`clean-fixed156.log`](verification/clean-fixed156.log) and
[`parallel-fixed156.log`](verification/parallel-fixed156.log). The manifest
[`docs/verification/sources.sha256`](verification/sources.sha256) lists all
2,753 verification inputs in path order: all 2,740 `.lean` files plus the 13
support files (`.github/workflows/palomar-preflight.yml`, `CITATION.cff`,
`LICENSE`, `comparator.json`, `formalization.yaml`, `lake-manifest.json`,
`lakefile.toml`, `lean-toolchain`, `scripts/check.py`, `scripts/check.sh`,
`scripts/compare.sh`, `scripts/deps.py`, and `scripts/honey_grid.py`).
Documentation, logs, and `.gitignore` are excluded from `Inputs SHA256`.

## Static contract checks

The pre-release static and header audit
([`audit-fixed156.log`](verification/audit-fixed156.log)) ran
`PalomarSubmission` (`ddcc35916cb3ba495cec18927839d9370e07e5b3`) and Lean
`--deps-json` / `--src-deps` checks on all 2,740 Lean files, confirming
`module` headers, the 10,000-line per-file cap, the 1,000-line / 100-KiB
`Challenge.lean` cap (992 lines, 101,294 bytes), sole `Mathlib` import in
`Challenge.lean`, zero unused modules outside `Solution`, exact 9-package
Mathlib closure, and exact match of the 156 targets, 173 definitions, and 3
standard axioms. The two metadata items flagged in that pre-release audit
(empty `project.authors` and `project.responsible_maintainers`) are populated
in this standalone repository's [`formalization.yaml`](../formalization.yaml)
and verified offline by `python3 -B scripts/check.py --manifest`, together with
ORCID checksum validation, official Apache-2.0 `LICENSE` matching, and complete
source-hygiene scanning.

## Reproducing from a fresh checkout

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
bash scripts/check.sh
CON_RON=/absolute/path/to/pinned/con-ron bash scripts/compare.sh
```

For parallel replay on multi-core Linux machines using the exact same export
and verification kernels, set
`export KONDO_DEV_THREADS=12 KONDO_DEV_CONRON_JOBS=12` before running
`scripts/check.sh` and `scripts/compare.sh`. `scripts/compare.sh` requires
Linux, `bubblewrap`, and the pinned `con-ron` binary (`v4.37.0-rc2`, SHA-256
`ef724495...`) from Palomar's checker manifest; it writes a temporary
comparator configuration enabling `con-ron --verified` while leaving the
committed `comparator.json` free of `external_kernels`.

On GitHub Actions,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`. Because the 12-thread replay peaked
at `15.72 GiB` cgroup RAM (single-process peak RSS `7.80 GiB`), full mechanical
replay is best suited to 32-GiB runners such as Palomar's
`palomar-namespace-16x32-v1`, whereas `mode=preflight` validates metadata and
sources on `palomar-standard-v1`. Hosted Palomar Registry acceptance, advisory
`nanoda` replay, and independent human peer review are outside the scope of
this local verification record.
