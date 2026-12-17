# One Input, Two Bytes

**VGSI Open Research · For a Safer Future**  
José Gonçalves · VGSI, Portugal · jose@vgsi.pt

Can a replacement allocation trace be checked on just one input? For the bounded byte stack defined here, **yes**. Both traces run on the same initial state selected from the reference alone. Compare success, remaining credits, final cursor and up to two output bytes. In this model, agreement implies identical complete results for *every* initial state, including arbitrary initial buffer contents.

The model was motivated by temporary storage in cryptographic computations. It concerns a single stack cursor, a common fill byte, clearing on release and failures that hide partial state. It has no pointers, concurrent clients, per-reservation tags or data-dependent control flow. A logical zero in a returned array gives no guarantee about other physical copies. The artifact makes no cryptanalytic or elapsed-time claim.

## A two-cell example

Start at cursor 1 with tag 7 and zero-cost moves. The reference moves down one cell, up two, then down one.

| Moves | Output from [0,0] | Output from [1,1] |
| --- | --- | --- |
| −1, +2, −1 | [7,0] | [7,0] |
| +1, −1 | [0,0] | [1,0] |
| −1, +1 | [7,0] | [7,1] |

All three return the same cursor and credits. A zero-filled input hides the difference in the last row. On the marked input the first byte catches one substitution and the last byte catches the other. Run `python3 -I -S -B demo.py` to reproduce this table.

## The exact criterion

An event spends a natural number of credits and changes the cursor by a signed integer. The profile of the reference is (T,D,L,U), the total charge, displacement, minimum and maximum prefix displacements, including the empty prefix. Select capacity U−L, credits T and cursor −L. Use the same tag v throughout both traces.

- If L < min(0,D), set the first byte to a value other than v.
- If U > max(0,D), set the last byte to a value other than zero.

The interior is arbitrary. Filling with 1 works unless v is 1, in which case 2 works. At zero capacity both reads are absent. At capacity one they coincide.

These conditions are necessary and sufficient for this fixed resource input to distinguish the reference from every inequivalent candidate. If a necessary marker is missing, a three-event candidate can move one extreme inward by one cell and still return the same complete array on that input. Necessity allows all integer moves and zero charges. The finite experimental alphabet only samples this trace language.

The result assumes both programs follow the specified semantics. If both event lists are known, comparing their profiles directly takes a linear number of integer operations and avoids allocating a witness array. Integer widths can grow with the trace. If successful results also reveal logical write counts, compare the sum of absolute moves as well.

## Reproduce

Tested on Linux x86-64, Python 3.12.16 and Lean 4.30.0-rc2. Use Bash, GNU coreutils, cmp, Python 3.10+ and the pinned Lean distribution with lean, leanchecker and leanc on PATH. With elan, install the toolchain named in `Proofs/lean-toolchain`. The build uses the Lean and Python standard libraries. No Mathlib or external dataset is required.

```bash
sha256sum --strict -c SHA256SUMS
bash verify.sh --quick
bash verify.sh --native
```

The quick check uses only Python and system tools. The full command repeats that check, builds the modules with warnings as errors, scans dependencies, replays all 16 proof modules and compares the five test drivers in the interpreter and native code with Python. It works in a fresh temporary directory. Final output should be `PASS`. The harness expects the supplied or locally generated test data.

| Check | Expected result |
| --- | --- |
| Environment scan | 16 modules, 413 constants, 278 theorem entries, including generated declarations |
| Single-trace rows | 79,386 total, 79,364 distinct encodings, 20,556 successes |
| Ordered pairs of 156 traces | 24,336 pairs, 398 profile matches, 374 matches including writes |
| Single-byte perturbations | 17,472 pairs, 4,092 equal results on success, 5,456 distinct, 7,924 joint failures |
| Initialization | 14 fixtures including the wrap at index 255 |
| Marked trials | 97,344 pair/tag trials, 1,592 equal profiles and no false positives |
| Weakened checks on those trials | 120 false positives with each single endpoint, 170 with both endpoints initially zero |

The marked trials reuse the pairs with tags 0, 1, 7 and 255. These counts are deterministic enumerations and include overlaps. The universal claims are Lean theorems. Test executions check implementations and examples.

## Map of the development

| Question | Lean source and entry points |
| --- | --- |
| How are traces summarized? | [ProfileXVI](Proofs/ProfileXVI.lean) · stream_correct, append |
| What is the concrete machine? | [ArenaXVII](Proofs/ArenaXVII.lean) · run, resize |
| When do abstract and array results agree? | [RefineXVII](Proofs/RefineXVII.lean) · refinement |
| Which bytes survive? | [RegionsXVII](Proofs/RegionsXVII.lean) · four_regions and [Residue](Proofs/Residue.lean) · residue_iff |
| What if no bytes are visible? | [Boundary](Proofs/Boundary.lean) · two_probes and [RefinementOrder](Proofs/RefinementOrder.lean) · single_probe |
| Does the result hold in context and with write counts? | [Observations](Proofs/Observations.lean) · full_iff, contextual_iff, counted_iff |
| How does a single input suffice? | [Sentinel](Proofs/Sentinel.lean) · marked_iff, sentinel |
| When are the markers necessary? | [Exact](Proofs/Exact.lean) · realise_profile, collision, exact_markers |

[CheckAudit](Proofs/CheckAudit.lean) rejects new local axioms and dependencies beyond propext, Classical.choice and Quot.sound. The scan covers the proof modules. It does not certify the C compiler, runtime, parsers or testing code.

## Provenance and reuse

This standalone package builds on the RECON XVI and XVII models, and on the ASTR4 XVII audit's arbitrary-data lemmas, logical-write checks, decoder and explicit corpus. The six subsequent proof modules are Boundary, Observations, RefinementOrder, Residue, Sentinel and Exact. The historical corpus retains its explicit arrays. The original Python generator diverged from Lean at index 255. [initial.patch](initial.patch) records the correction already applied to [fixtures_fixed.py](fixtures_fixed.py).

The author directed the project and requested both formal and experimental checks. OpenAI ChatGPT and Codex tools assisted with reasoning, implementation, proofs, test design, literature searches and writing. ASTR4 denotes an earlier audit workflow. This software is available for independent reproduction. Peer review and machine checking serve different purposes.

The code, documentation and synthetic fixtures in this repository are licensed under [MIT](LICENSE). See [CITATION.cff](CITATION.cff). Please report the toolchain, command, first discrepancy and smallest reproducible trace when submitting a counterexample.
