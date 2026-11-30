# Small Turing machines whose halting is equivalent to the inconsistency of ZF(C)

Written 2026-11-29 for milestone E7. The Lean side is `lean/QuiverMutation/Exec/ZFMachine.lean`.

## Result

| machine | states | theorem (external, hypothesis-free) | checked in | used in Lean as |
|---|---|---|---|---|
| **K211** (S. Patel, 12 Nov 2026) | 211 + halt | blank-tape halting ⟺ ZFC ⊢ ⊥ | Lean 4.32.1; PA in Metamath Zero | `zfTable`, `zf_halts_iff`, `zfTable_N` |
| **K215** (V. Reshetnikov, 21 Oct 2026; PA proof by E. Glazer) | 215 + halt | blank-tape halting ⟺ ZFC ⊢ ⊥ | Lean 4.32.0; Rocq 9.1.0; PA in Metamath Zero | `zfTable215`, `zf215_halts_iff`, `zfTable215_N` |

What the project proves (`ZFMachine.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`):
- `zf_halts_iff : zfTable.Halts [] ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable [])`.
- `zfTable_N : NT (presRels (simMachine zfTable)) = 1106473906422867260`, so both quivers are
  `N × N` with `N ≈ 1.11 · 10¹⁸`.
- The same for K215: `N = 1192230258481367372`.
- `k211Std_parse` / `k215Std_parse` (`decide +kernel`): the Lean transcription equals the parse
  of the verbatim lines of the published table file.

**What is external.** "K211 halts ⟺ ZFC is inconsistent" is **not** proved in this project. It is
the cited external theorem below.

**The gap between the two.** The external developments define their own Turing-machine
semantics. Here halting is Mathlib TM0 halting of the table produced by `stdToTM0`
(`Exec/PerProgram.lean`):
- each standard write-and-move step becomes two TM0 steps;
- the halt label is a state with no transitions.

That this matches "reaches the halt label" is argued in the `stdToTM0` docstring. It is not a Lean
theorem.

### Sizes (`sizesOf`, proved equal to the definitions by `sizes_spec`)

| machine | TM0 nQ | nS | M | quads | generators | relators | mT | **N** |
|---|---|---|---|---|---|---|---|---|
| K211 | 636 | 2 | 1,277 | 5,730 | 5,734 | 22,922 | 262,972,656 | **1,106,473,906,422,867,260** |
| K215 | 648 | 2 | 1,301 | 5,838 | 5,842 | 23,354 | 272,973,240 | **1,192,230,258,481,367,372** |

The halt label is kept as an explicit state with no transitions, which gives `nQ = 3 · (211 + 1)`.
Mapping K211's single halting transition (the only row into state 211) to `none` instead would give `nQ = 633` and
`N = 1,085,777,942,525,759,432` (about 2% smaller), at the cost of a less literal transcription.

## Provenance of the chosen machines

### K211

**Source:** the review packet `K211-review-by-email.zip`, linked from the bbchallenge wiki page
*Logical independence* (row "211, 17 Nov 2026, Shivam Patel, Lean proof and replay").

**Download URLs** (2026-11-29):
- `https://wiki.bbchallenge.org/w/images/b/b9/K211-review-by-email.zip`
- `https://wiki.bbchallenge.org/w/images/6/6c/K211-paper.pdf`

**Local copies:** `docs/papers/k211-patel/`, the zip and its extraction `K211-review-by-email/`.

**SHA-256:**
- zip: `8a904ee7e0aea88d49ba0e7ca71e102df3ef019038ed8e162bda125476ea83b1`
- pdf: `0e90c97be262e07bf1b5fd539bf998c72ce3048343b1038e456b1340df63f460`

**Table:** `K211-review-by-email/K211.tm`, SHA-256
`110b226cc8fad87df54ecff82e2f73356b3f0620267e55e2a5ce5be1f03f4e49`. This equals the canonical
hash stated in the packet README and is identical to `ordinary/K211.tm`.
- 211 working states `0 … 210` and halt label `211`.
- 422 rows `q r w D q'`, preceded by the header `#! start 0`.
- Two symbols, a two-way infinite tape, blank `0`, start state `0`.

**Lean** (`formal/lean/K211.lean`), Lean 4.32.1. The packet's expected axiom report is
`[propext, Classical.choice, Quot.sound]`:

```lean
theorem k211_blank_halts_iff_zfc_refutation :
    (∃ t, (K211Physical.run t K211Frame.blank).state = 211) ↔
      BProv ZFCax_s [] Form.fBot
```

**PA in Metamath Zero** (`formal/pa/k211_halts_iff_zfc.mm0`), checked by `mm0-c` over the 26 axioms
of Glazer's `peano.mm0`. Here `zfcInconsistent` unfolds to `zfcProvable sfBot`, the existence of a
coded finite ZFC proof of falsity:

```
theorem k211Literal_halts_iff_ZFC: $ k211LiteralHalts <-> zfcInconsistent $;
```

The PA replay needs a 503 MiB certificate extension that is not in the compact packet; it is in
`K211-independent-review.zip`.

**Construction:** a four-state saving on Reshetnikov's K215.

**Not replayed here:** I did not run either proof checker (we may not execute downloaded code). I
read the theorem statements and checked the table hash only.

### K215

**Table:** `candidate-k215/k215.tm` in Vladimir Reshetnikov's ProveIt repository, commit
`c9dc79323429112c698100f3226a6e4d56c8b782` (the commit pinned by the bbchallenge wiki and by the
K211 packet).
- Raw URL: `https://raw.githubusercontent.com/VladimirReshetnikov/ProveIt/c9dc79323429112c698100f3226a6e4d56c8b782/Computability/BusyBeaver/Research/ZFC/candidate-k215/k215.tm`
- Local copy: `docs/papers/k215/candidate-k215_k215.tm`
- SHA-256 `fdbcef0825886035c3091c8537a69535bc96f9e265f0ae45863543d40ae70090`, as published.
- 215 working states `0 … 214`, halt label `215`, 430 rows, same format as K211.
- The native table, SHA `9683d6ed…e4b2`, is also downloaded.

**Lean 4.32.0:**

```lean
KEndpoint215.blank_halts_iff_zfc_refutation : BlankHalts machine215 ↔ BProv ZFCax_s [] Form.fBot
```

Its endpoint axioms are `propext`, `Classical.choice` and `Quot.sound`
(`k225-formal/verification/k215/README.md`, downloaded as
`docs/papers/k215/k225-formal_verification_k215_README.md`).

**Rocq 9.1.0 / rocq-stdlib 9.0.0:** `K215F.CorrectDense215.tm215_halts_iff_ZFC_inconsistent`. Its
endpoint dependency reports are closed. `coqchk` lists 3 library utility axioms that do not occur in
the endpoints.

**PA in Metamath Zero (Elliot Glazer):** `github.com/elliotglazer/k215-pa`, commit
`47c4e7ff5aa18c71f24fcd13558e6de801af2a0a` (README downloaded as
`docs/papers/k215/glazer-k215-pa_README.md`). It states:

```
theorem K215_halts_iff_ZFC_inconsistent_final: $ k215LiteralHalts <-> zfcInconsistent $;
```

It is checked by `mm0-c` over the 26 PA axioms, with public binaries on Zenodo, record 23872596.
This is the "Glazer K215, PA proof in Metamath Zero" announced in October 2026. The machine itself
is Reshetnikov's.

## Other candidates examined and why they were not chosen

| machine | states | what is (machine-)proved | why not chosen |
|---|---|---|---|
| ZF192 (James Chang, `github.com/jamesyc/BusyBeaver`, cloned at `88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc`, 2026-11-23) | 192 | Lean 4.35.0. `nonhalting_of_consistent : Consistent → ¬ Halts machine blank`, plus a conditional independence claim `Exact192Claim` (`Solution.lean`) | **No converse.** Halting → ZF inconsistent follows, but "ZF inconsistent → halts" is not claimed. This is an independence machine, not an iff. Table `ZF192/data/zf192.tm`, SHA `be1db915…5585`. |
| ZF207, ZF209 (same repository) | 207, 209 | Lean. `Exact207Claim` / `Exact209Claim`, the same conditional-independence form | no iff |
| K230 (Elliot Glazer, `github.com/elliotglazer/k230-rocq`) | 230 | Rocq 9.1, axiom-free: `halts tm c0 <-> StandardZFC ⊢TC ⊥` | a valid iff, but larger than K211/K215; not downloaded |
| 254 (Mira / J. Ketchersid, Rocq), 335 (J. Ketchersid, `github.com/jeff87654/busy-beaver`, ZF) | 254, 335 | per the wiki: Rocq formalizations | larger; not inspected in detail |
| tiny-zf (`github.com/aimir/tiny-zf`) | 308 | partial Lean proofs (coordinator's note) | larger, incomplete; not inspected |
| Riebel 2023 (bachelor thesis) / O'Rear 748 | 745 / 748 | paper proofs | not machine-checked; larger |

The wiki's "Results by theory" table gives `192` as the best ZF/ZFC/NBG bound, but that number comes
from the independence-type machine ZF192. Among the machines with a machine-checked **iff**, K211 is
the smallest found (2026-11-29).

## Downloads (data only; nothing was executed)

- `docs/papers/k211-patel/`: zip, pdf and the extracted packet (3.8 MB).
- `docs/papers/k215/`: two tables and three READMEs (64 KB).
- `docs/papers/jamesyc-BusyBeaver/`: shallow clone, 71 MB. Only `ZF192/` was inspected; it can be
  trimmed before committing.

**Transcription method:** the Lean literals were generated by `lean/scratch-Z/assemble.py` and
`gen.py` (run with `python3 -I`) from the `.tm` files. Their agreement with the verbatim file lines
is the Lean theorem `k211Std_parse` / `k215Std_parse`.
