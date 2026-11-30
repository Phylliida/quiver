import QuiverMutation.Exec.PerProgram

/-!
# Two explicit quivers whose mutation equivalence is equivalent to the inconsistency of ZFC

Part of milestone E7 of `docs/executable/BLUEPRINT-E.md`. Provenance of the machines:
`docs/executable/ZF-MACHINES.md`; the downloaded tables are in `docs/papers/k211-patel/` and
`docs/papers/k215/`.

## What is proved here

For the 211-state machine **K211** (Shivam Patel, November 2026) we transcribe the published table
`K211.tm` (SHA-256 `110b226cc8fad87df54ecff82e2f73356b3f0620267e55e2a5ce5be1f03f4e49`), check the
transcription against the verbatim lines of that file by `decide +kernel` (`k211Std_parse`), turn it
into a Mathlib TM0 table `zfTable` (`stdToTM0`, 3 · 212 = 636 states, 2 symbols), and prove

* `zf_halts_iff : zfTable.Halts [] ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable [])`,
* `zfTable_N : NT (presRels (simMachine zfTable)) = 1106473906422867260`
  (the two quivers are `N × N` integer matrices with `N ≈ 1.1 · 10¹⁸`).

The same is done for the 215-state machine **K215** (`zfTable215`, `zf215_halts_iff`,
`zfTable215_N = 1192230258481367372`), whose ZFC theorem has independent proofs in Lean, Rocq and
(by Elliot Glazer) in Peano arithmetic in Metamath Zero.

## What is NOT proved here (external results)

* **"K211 halts ⟺ ZFC is inconsistent" is an external theorem, not proved in this project.** The
  statement "K211, started in state 0 on the all-zero two-way infinite tape, reaches its halt label
  211 after finitely many steps iff there is a finite ZFC derivation of falsity" is proved, with no
  hypotheses, (a) in Lean 4.32.1 as `k211_blank_halts_iff_zfc_refutation` (axioms `propext`,
  `Classical.choice`, `Quot.sound`), and (b) in first-order Peano arithmetic, in Metamath Zero, as
  `k211Literal_halts_iff_ZFC` (S. Patel, *A 211-state Turing machine for ZFC consistency*, review
  packet of 12 Nov 2026, `https://wiki.bbchallenge.org/w/images/b/b9/K211-review-by-email.zip`).
* For K215: Lean 4.32.0 `KEndpoint215.blank_halts_iff_zfc_refutation`, Rocq 9.1.0
  `K215F.CorrectDense215.tm215_halts_iff_ZFC_inconsistent` (V. Reshetnikov, ProveIt
  `c9dc7932…`), and PA/Metamath Zero `K215_halts_iff_ZFC_inconsistent_final` (E. Glazer,
  `github.com/elliotglazer/k215-pa` at `47c4e7ff…`).
* Those developments use their own definitions of the machine semantics. Here the halting notion
  is Mathlib's TM0 semantics of `zfTable` (`UnivTable.Halts`), obtained from the standard
  (write-and-move) table by `stdToTM0` of `Exec/PerProgram.lean`: a standard step becomes two TM0
  steps through an intermediate state, and the halt label (state 211, resp. 215) has no
  transitions, so `zfTable` halts exactly when the standard machine reaches the halt label. This
  correspondence is argued in `PerProgram.lean` (docstring of `stdToTM0`) and is not a Lean
  theorem.

Hence, combining `zf_halts_iff` with the external theorem: **ZFC is inconsistent iff the two
explicit quivers `srcQuiver zfTable` and `tgtQuiver zfTable []` are mutation equivalent.**

## Table format

`K211.tm` and `k215.tm` start with the line `#! start 0`, followed by one line `q r w D q'` per
transition (state, read symbol, written symbol, `L`/`R`, next state), sorted by `(q, r)`; the halt
label has no lines. `parseTM` reads the list of lines; `k211File`/`k215File` are the lines of the
files, verbatim (each file is these lines, each followed by a newline).
-/

namespace Exec

open WordProblem Tang QuiverMutation

/-! ## Reading the table files -/

/-- Splits a character list at spaces (dropping empty tokens). -/
def tmTokens (cs : List Char) : List (List Char) :=
  (cs.splitOn ' ').filter (· ≠ [])

/-- A decimal numeral. -/
def tmNat? (t : List Char) : Option ℕ :=
  if t ≠ [] ∧ t.all Char.isDigit then some (t.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- A direction letter. -/
def tmDir? : List Char → Option Turing.Dir
  | ['L'] => some .left
  | ['R'] => some .right
  | _ => none

/-- One line `q r w D q'`. -/
def tmRow? (s : String) : Option (ℕ × ℕ × ℕ × Turing.Dir × ℕ) :=
  match tmTokens s.toList with
  | [q, r, w, d, y] => do
      let q ← tmNat? q
      let r ← tmNat? r
      let w ← tmNat? w
      let d ← tmDir? d
      let y ← tmNat? y
      pure (q, r, w, d, y)
  | _ => none

/-- All rows, checking that row `i` is the transition of state `i / 2` on symbol `i % 2`. -/
def tmRows : ℕ → List String → Option (List StdEntry)
  | _, [] => some []
  | i, l :: ls => do
      let (q, r, w, d, y) ← tmRow? l
      if q = i / 2 ∧ r = i % 2 then
        let rest ← tmRows (i + 1) ls
        pure (some (w, d, y) :: rest)
      else none

/-- Reads the lines of a table file (`#! start 0`, then the rows `q r w D q'` sorted by `(q, r)`,
two symbols) into the standard-machine list of `PerProgram` (entry `2 q + r`), with one extra state,
the halt label, which has no transitions. -/
def parseTM : List String → Option (List StdEntry)
  | "#! start 0" :: rows => (tmRows 0 rows).map (· ++ [none, none])
  | _ => none

/-! ## K211 -/

/-- The 423 lines of `K211.tm` (SHA-256 `110b226c…4e49`), verbatim: 211 working states `0 … 210`,
two symbols, start state `0`, halt label `211`. -/
def k211File : List String :=
  ["#! start 0",
   "0 0 1 R 1",
   "0 1 1 R 0",
   "1 0 0 R 2",
   "1 1 0 R 0",
   "2 0 1 R 3",
   "2 1 1 L 4",
   "3 0 1 L 5",
   "3 1 1 L 6",
   "4 0 0 L 5",
   "4 1 1 L 4",
   "5 0 0 L 7",
   "5 1 1 L 4",
   "6 0 0 L 8",
   "6 1 0 L 9",
   "7 0 1 R 10",
   "7 1 0 L 7",
   "8 0 0 L 7",
   "8 1 0 L 8",
   "9 0 1 L 6",
   "9 1 1 L 9",
   "10 0 0 R 10",
   "10 1 0 R 11",
   "11 0 0 L 12",
   "11 1 0 R 11",
   "12 0 1 L 13",
   "12 1 0 L 13",
   "13 0 0 L 13",
   "13 1 1 L 14",
   "14 0 0 L 15",
   "14 1 1 L 14",
   "15 0 0 R 16",
   "15 1 1 R 17",
   "16 0 1 R 16",
   "16 1 1 L 18",
   "17 0 0 L 14",
   "17 1 0 L 19",
   "18 0 0 R 20",
   "18 1 1 L 15",
   "19 0 0 R 21",
   "19 1 0 L 20",
   "20 0 0 L 14",
   "20 1 0 L 17",
   "21 0 0 R 21",
   "21 1 1 R 22",
   "22 0 0 R 23",
   "22 1 1 R 24",
   "23 0 0 R 25",
   "23 1 1 R 26",
   "24 0 0 R 27",
   "24 1 1 R 28",
   "25 0 0 R 29",
   "25 1 0 L 5",
   "26 0 0 R 30",
   "26 1 1 R 31",
   "27 0 0 R 32",
   "27 1 1 R 33",
   "28 0 0 R 34",
   "28 1 1 R 35",
   "29 0 0 L 36",
   "29 1 0 R 37",
   "30 0 0 R 38",
   "30 1 1 R 39",
   "31 0 0 R 38",
   "31 1 1 R 40",
   "32 0 0 R 41",
   "32 1 1 R 42",
   "33 0 0 R 43",
   "33 1 1 R 44",
   "34 0 0 R 45",
   "34 1 1 R 46",
   "35 0 0 R 40",
   "35 1 1 R 47",
   "36 0 0 L 28",
   "36 1 1 R 48",
   "37 0 0 R 49",
   "37 1 1 R 37",
   "38 0 0 L 36",
   "38 1 0 R 50",
   "39 0 0 R 29",
   "39 1 1 L 51",
   "40 0 0 L 52",
   "40 1 1 L 53",
   "41 0 0 R 29",
   "41 1 1 R 54",
   "42 0 0 R 55",
   "42 1 1 R 39",
   "43 0 0 R 56",
   "43 1 0 R 57",
   "44 0 0 R 58",
   "44 1 0 L 12",
   "45 0 0 R 56",
   "45 1 0 R 59",
   "46 0 0 R 60",
   "46 1 1 R 61",
   "47 0 0 R 62",
   "47 1 1 R 63",
   "48 0 0 R 64",
   "48 1 1 R 65",
   "49 0 0 R 12",
   "49 1 1 R 49",
   "50 0 0 R 66",
   "50 1 1 R 50",
   "51 0 0 R 67",
   "51 1 1 L 68",
   "52 0 0 R 69",
   "52 1 1 R 70",
   "53 0 0 R 43",
   "53 1 1 R 71",
   "54 0 0 R 69",
   "54 1 1 R 72",
   "55 0 0 L 73",
   "55 1 1 L 54",
   "56 0 0 L 74",
   "56 1 0 R 0",
   "57 0 0 R 75",
   "57 1 1 R 57",
   "58 0 0 R 76",
   "58 1 0 R 59",
   "59 0 0 R 77",
   "59 1 1 R 59",
   "60 0 0 R 45",
   "60 1 1 R 78",
   "61 0 0 R 79",
   "61 1 1 R 68",
   "62 0 0 R 80",
   "62 1 1 R 211",
   "63 0 0 L 81",
   "63 1 1 R 53",
   "64 0 0 L 82",
   "64 1 1 L 83",
   "65 0 0 R 84",
   "65 1 1 R 85",
   "66 0 0 R 59",
   "66 1 1 R 66",
   "67 0 0 R 56",
   "67 1 0 R 77",
   "68 0 0 R 86",
   "68 1 1 R 53",
   "69 0 0 R 76",
   "69 1 0 R 66",
   "70 0 0 L 27",
   "70 1 1 R 87",
   "71 0 0 R 88",
   "71 1 0 L 12",
   "72 0 0 R 89",
   "72 1 0 L 90",
   "73 0 0 R 91",
   "73 1 1 R 90",
   "74 0 1 R 74",
   "74 1 1 L 13",
   "75 0 0 R 50",
   "75 1 1 R 75",
   "76 0 0 L 74",
   "76 1 0 R 92",
   "77 0 0 R 93",
   "77 1 1 R 77",
   "78 0 0 R 36",
   "78 1 1 R 94",
   "79 0 0 R 73",
   "79 1 1 R 95",
   "80 0 0 R 96",
   "80 1 1 R 97",
   "81 0 0 R 98",
   "81 1 1 R 99",
   "82 0 0 L 100",
   "82 1 1 L 101",
   "83 0 0 R 102",
   "83 1 1 R 103",
   "84 0 0 R 104",
   "84 1 1 R 105",
   "85 0 0 R 106",
   "85 1 1 R 80",
   "86 0 0 R 107",
   "86 1 1 R 108",
   "87 0 0 R 109",
   "87 1 0 L 12",
   "88 0 0 L 41",
   "88 1 1 L 86",
   "89 0 0 R 110",
   "89 1 1 R 111",
   "90 0 0 R 40",
   "90 1 0 L 12",
   "91 0 0 R 56",
   "91 1 0 R 93",
   "92 0 0 R 112",
   "92 1 1 R 92",
   "93 0 0 R 37",
   "93 1 1 R 93",
   "94 0 0 R 113",
   "94 1 1 R 114",
   "95 0 0 R 115",
   "95 1 1 R 116",
   "96 0 0 R 117",
   "96 1 1 R 43",
   "97 0 0 R 118",
   "97 1 1 R 119",
   "98 0 0 R 32",
   "98 1 1 R 120",
   "99 0 0 R 121",
   "99 1 1 R 122",
   "100 0 0 R 104",
   "100 1 1 R 123",
   "101 0 0 R 124",
   "101 1 1 R 125",
   "102 0 0 R 126",
   "102 1 1 R 127",
   "103 0 0 R 128",
   "103 1 1 R 129",
   "104 0 0 R 79",
   "104 1 1 R 130",
   "105 0 0 R 79",
   "105 1 1 R 131",
   "106 0 0 R 132",
   "106 1 1 R 133",
   "107 0 0 R 56",
   "107 1 0 R 75",
   "108 0 0 R 109",
   "108 1 1 R 55",
   "109 0 0 R 76",
   "109 1 0 R 93",
   "110 0 0 R 43",
   "110 1 0 L 11",
   "111 0 0 R 55",
   "111 1 1 R 90",
   "112 0 1 R 0",
   "112 1 1 R 92",
   "113 0 0 R 81",
   "113 1 1 R 73",
   "114 0 0 L 134",
   "114 1 1 R 105",
   "115 0 0 R 135",
   "115 1 1 R 87",
   "116 0 0 R 136",
   "116 1 1 R 137",
   "117 0 0 R 107",
   "117 1 1 R 119",
   "118 0 0 L 138",
   "118 1 0 L 13",
   "119 0 0 R 110",
   "119 1 0 L 8",
   "120 0 0 R 139",
   "120 1 1 R 105",
   "121 0 0 R 140",
   "121 1 1 R 137",
   "122 0 0 R 136",
   "122 1 1 R 141",
   "123 0 0 R 142",
   "123 1 1 R 128",
   "124 0 0 R 109",
   "124 1 1 R 109",
   "125 0 0 R 143",
   "125 1 1 R 144",
   "126 0 0 R 105",
   "126 1 1 R 104",
   "127 0 0 R 99",
   "127 1 1 R 124",
   "128 0 0 R 127",
   "128 1 1 R 99",
   "129 0 0 R 64",
   "129 1 1 R 109",
   "130 0 0 R 145",
   "130 1 1 R 33",
   "131 0 0 R 51",
   "131 1 1 R 139",
   "132 0 0 R 63",
   "132 1 1 R 146",
   "133 0 0 R 147",
   "133 1 1 R 148",
   "134 0 0 R 149",
   "134 1 1 R 150",
   "135 0 0 L 36",
   "135 1 0 R 49",
   "136 0 0 R 151",
   "136 1 1 R 152",
   "137 0 0 R 55",
   "137 1 1 R 140",
   "138 0 0 R 86",
   "138 1 1 R 151",
   "139 0 0 R 43",
   "139 1 1 R 153",
   "140 0 0 R 135",
   "140 1 1 L 70",
   "141 0 0 R 55",
   "141 1 1 R 154",
   "142 0 0 R 155",
   "142 1 1 R 156",
   "143 0 0 R 157",
   "143 1 1 R 158",
   "144 0 0 L 159",
   "144 1 1 R 160",
   "145 0 0 R 45",
   "145 1 1 L 138",
   "146 0 0 R 99",
   "146 1 1 R 161",
   "147 0 0 R 144",
   "147 1 1 R 134",
   "148 0 0 R 111",
   "148 1 1 R 51",
   "149 0 0 R 156",
   "149 1 1 R 162",
   "150 0 0 R 80",
   "150 1 1 R 118",
   "151 0 0 R 91",
   "151 1 1 R 88",
   "152 0 0 L 52",
   "152 1 1 R 163",
   "153 0 0 R 152",
   "153 1 0 L 12",
   "154 0 0 R 164",
   "154 1 0 L 12",
   "155 0 0 R 105",
   "155 1 1 R 61",
   "156 0 0 R 99",
   "156 1 1 L 103",
   "157 0 0 R 61",
   "157 1 1 R 83",
   "158 0 0 R 165",
   "158 1 1 R 166",
   "159 0 0 R 127",
   "159 1 1 R 167",
   "160 0 0 R 61",
   "160 1 1 R 104",
   "161 0 0 R 81",
   "161 1 1 R 126",
   "162 0 0 R 168",
   "162 1 1 R 169",
   "163 0 0 R 52",
   "163 1 1 L 39",
   "164 0 0 R 124",
   "164 1 1 R 124",
   "165 0 0 R 84",
   "165 1 1 R 156",
   "166 0 0 R 170",
   "166 1 1 R 156",
   "167 0 0 R 114",
   "167 1 1 R 171",
   "168 0 0 R 99",
   "168 1 1 R 172",
   "169 0 0 R 173",
   "169 1 1 R 174",
   "170 0 0 R 104",
   "170 1 1 R 61",
   "171 0 0 R 102",
   "171 1 1 R 175",
   "172 0 0 R 165",
   "172 1 1 R 176",
   "173 0 0 R 177",
   "173 1 1 R 178",
   "174 0 0 R 179",
   "174 1 1 R 180",
   "175 0 0 R 181",
   "175 1 1 R 104",
   "176 0 0 R 124",
   "176 1 1 R 166",
   "177 0 0 R 182",
   "177 1 1 R 183",
   "178 0 0 L 184",
   "178 1 1 R 185",
   "179 0 0 L 186",
   "179 1 1 L 83",
   "180 0 0 R 178",
   "180 1 1 R 145",
   "181 0 0 R 82",
   "181 1 1 R 178",
   "182 0 0 R 187",
   "182 1 1 R 159",
   "183 0 0 R 186",
   "183 1 1 R 188",
   "184 0 0 R 179",
   "184 1 1 R 189",
   "185 0 0 R 82",
   "185 1 1 R 99",
   "186 0 0 R 168",
   "186 1 1 R 82",
   "187 0 0 R 124",
   "187 1 1 R 179",
   "188 0 0 R 128",
   "188 1 1 R 190",
   "189 0 0 R 179",
   "189 1 1 R 191",
   "190 0 0 R 192",
   "190 1 1 R 184",
   "191 0 0 R 193",
   "191 1 1 R 194",
   "192 0 0 R 195",
   "192 1 1 R 196",
   "193 0 0 R 185",
   "193 1 1 R 178",
   "194 0 0 R 197",
   "194 1 1 R 193",
   "195 0 0 R 198",
   "195 1 1 R 181",
   "196 0 0 R 142",
   "196 1 1 R 199",
   "197 0 0 R 179",
   "197 1 1 R 200",
   "198 0 0 R 101",
   "198 1 1 R 201",
   "199 0 0 R 202",
   "199 1 1 R 203",
   "200 0 0 R 204",
   "200 1 1 R 204",
   "201 0 0 R 179",
   "201 1 1 R 205",
   "202 0 0 R 100",
   "202 1 1 R 206",
   "203 0 0 R 207",
   "203 1 1 R 194",
   "204 0 0 R 160",
   "204 1 1 L 208",
   "205 0 0 R 64",
   "205 1 1 R 209",
   "206 0 0 R 170",
   "206 1 1 R 204",
   "207 0 0 R 126",
   "207 1 1 R 210",
   "208 0 0 R 144",
   "208 1 1 R 165",
   "209 0 0 R 102",
   "209 1 1 R 64",
   "210 0 0 R 126",
   "210 1 1 R 158"]

/-- K211 as a standard machine (`StdEntry` list; entry `2 q + r`); state `211` is the halt label. -/
def k211Std : List StdEntry :=
  [some (1, .right, 1), some (1, .right, 0),  -- state 0
   some (0, .right, 2), some (0, .right, 0),  -- state 1
   some (1, .right, 3), some (1, .left, 4),  -- state 2
   some (1, .left, 5), some (1, .left, 6),  -- state 3
   some (0, .left, 5), some (1, .left, 4),  -- state 4
   some (0, .left, 7), some (1, .left, 4),  -- state 5
   some (0, .left, 8), some (0, .left, 9),  -- state 6
   some (1, .right, 10), some (0, .left, 7),  -- state 7
   some (0, .left, 7), some (0, .left, 8),  -- state 8
   some (1, .left, 6), some (1, .left, 9),  -- state 9
   some (0, .right, 10), some (0, .right, 11),  -- state 10
   some (0, .left, 12), some (0, .right, 11),  -- state 11
   some (1, .left, 13), some (0, .left, 13),  -- state 12
   some (0, .left, 13), some (1, .left, 14),  -- state 13
   some (0, .left, 15), some (1, .left, 14),  -- state 14
   some (0, .right, 16), some (1, .right, 17),  -- state 15
   some (1, .right, 16), some (1, .left, 18),  -- state 16
   some (0, .left, 14), some (0, .left, 19),  -- state 17
   some (0, .right, 20), some (1, .left, 15),  -- state 18
   some (0, .right, 21), some (0, .left, 20),  -- state 19
   some (0, .left, 14), some (0, .left, 17),  -- state 20
   some (0, .right, 21), some (1, .right, 22),  -- state 21
   some (0, .right, 23), some (1, .right, 24),  -- state 22
   some (0, .right, 25), some (1, .right, 26),  -- state 23
   some (0, .right, 27), some (1, .right, 28),  -- state 24
   some (0, .right, 29), some (0, .left, 5),  -- state 25
   some (0, .right, 30), some (1, .right, 31),  -- state 26
   some (0, .right, 32), some (1, .right, 33),  -- state 27
   some (0, .right, 34), some (1, .right, 35),  -- state 28
   some (0, .left, 36), some (0, .right, 37),  -- state 29
   some (0, .right, 38), some (1, .right, 39),  -- state 30
   some (0, .right, 38), some (1, .right, 40),  -- state 31
   some (0, .right, 41), some (1, .right, 42),  -- state 32
   some (0, .right, 43), some (1, .right, 44),  -- state 33
   some (0, .right, 45), some (1, .right, 46),  -- state 34
   some (0, .right, 40), some (1, .right, 47),  -- state 35
   some (0, .left, 28), some (1, .right, 48),  -- state 36
   some (0, .right, 49), some (1, .right, 37),  -- state 37
   some (0, .left, 36), some (0, .right, 50),  -- state 38
   some (0, .right, 29), some (1, .left, 51),  -- state 39
   some (0, .left, 52), some (1, .left, 53),  -- state 40
   some (0, .right, 29), some (1, .right, 54),  -- state 41
   some (0, .right, 55), some (1, .right, 39),  -- state 42
   some (0, .right, 56), some (0, .right, 57),  -- state 43
   some (0, .right, 58), some (0, .left, 12),  -- state 44
   some (0, .right, 56), some (0, .right, 59),  -- state 45
   some (0, .right, 60), some (1, .right, 61),  -- state 46
   some (0, .right, 62), some (1, .right, 63),  -- state 47
   some (0, .right, 64), some (1, .right, 65),  -- state 48
   some (0, .right, 12), some (1, .right, 49),  -- state 49
   some (0, .right, 66), some (1, .right, 50),  -- state 50
   some (0, .right, 67), some (1, .left, 68),  -- state 51
   some (0, .right, 69), some (1, .right, 70),  -- state 52
   some (0, .right, 43), some (1, .right, 71),  -- state 53
   some (0, .right, 69), some (1, .right, 72),  -- state 54
   some (0, .left, 73), some (1, .left, 54),  -- state 55
   some (0, .left, 74), some (0, .right, 0),  -- state 56
   some (0, .right, 75), some (1, .right, 57),  -- state 57
   some (0, .right, 76), some (0, .right, 59),  -- state 58
   some (0, .right, 77), some (1, .right, 59),  -- state 59
   some (0, .right, 45), some (1, .right, 78),  -- state 60
   some (0, .right, 79), some (1, .right, 68),  -- state 61
   some (0, .right, 80), some (1, .right, 211),  -- state 62
   some (0, .left, 81), some (1, .right, 53),  -- state 63
   some (0, .left, 82), some (1, .left, 83),  -- state 64
   some (0, .right, 84), some (1, .right, 85),  -- state 65
   some (0, .right, 59), some (1, .right, 66),  -- state 66
   some (0, .right, 56), some (0, .right, 77),  -- state 67
   some (0, .right, 86), some (1, .right, 53),  -- state 68
   some (0, .right, 76), some (0, .right, 66),  -- state 69
   some (0, .left, 27), some (1, .right, 87),  -- state 70
   some (0, .right, 88), some (0, .left, 12),  -- state 71
   some (0, .right, 89), some (0, .left, 90),  -- state 72
   some (0, .right, 91), some (1, .right, 90),  -- state 73
   some (1, .right, 74), some (1, .left, 13),  -- state 74
   some (0, .right, 50), some (1, .right, 75),  -- state 75
   some (0, .left, 74), some (0, .right, 92),  -- state 76
   some (0, .right, 93), some (1, .right, 77),  -- state 77
   some (0, .right, 36), some (1, .right, 94),  -- state 78
   some (0, .right, 73), some (1, .right, 95),  -- state 79
   some (0, .right, 96), some (1, .right, 97),  -- state 80
   some (0, .right, 98), some (1, .right, 99),  -- state 81
   some (0, .left, 100), some (1, .left, 101),  -- state 82
   some (0, .right, 102), some (1, .right, 103),  -- state 83
   some (0, .right, 104), some (1, .right, 105),  -- state 84
   some (0, .right, 106), some (1, .right, 80),  -- state 85
   some (0, .right, 107), some (1, .right, 108),  -- state 86
   some (0, .right, 109), some (0, .left, 12),  -- state 87
   some (0, .left, 41), some (1, .left, 86),  -- state 88
   some (0, .right, 110), some (1, .right, 111),  -- state 89
   some (0, .right, 40), some (0, .left, 12),  -- state 90
   some (0, .right, 56), some (0, .right, 93),  -- state 91
   some (0, .right, 112), some (1, .right, 92),  -- state 92
   some (0, .right, 37), some (1, .right, 93),  -- state 93
   some (0, .right, 113), some (1, .right, 114),  -- state 94
   some (0, .right, 115), some (1, .right, 116),  -- state 95
   some (0, .right, 117), some (1, .right, 43),  -- state 96
   some (0, .right, 118), some (1, .right, 119),  -- state 97
   some (0, .right, 32), some (1, .right, 120),  -- state 98
   some (0, .right, 121), some (1, .right, 122),  -- state 99
   some (0, .right, 104), some (1, .right, 123),  -- state 100
   some (0, .right, 124), some (1, .right, 125),  -- state 101
   some (0, .right, 126), some (1, .right, 127),  -- state 102
   some (0, .right, 128), some (1, .right, 129),  -- state 103
   some (0, .right, 79), some (1, .right, 130),  -- state 104
   some (0, .right, 79), some (1, .right, 131),  -- state 105
   some (0, .right, 132), some (1, .right, 133),  -- state 106
   some (0, .right, 56), some (0, .right, 75),  -- state 107
   some (0, .right, 109), some (1, .right, 55),  -- state 108
   some (0, .right, 76), some (0, .right, 93),  -- state 109
   some (0, .right, 43), some (0, .left, 11),  -- state 110
   some (0, .right, 55), some (1, .right, 90),  -- state 111
   some (1, .right, 0), some (1, .right, 92),  -- state 112
   some (0, .right, 81), some (1, .right, 73),  -- state 113
   some (0, .left, 134), some (1, .right, 105),  -- state 114
   some (0, .right, 135), some (1, .right, 87),  -- state 115
   some (0, .right, 136), some (1, .right, 137),  -- state 116
   some (0, .right, 107), some (1, .right, 119),  -- state 117
   some (0, .left, 138), some (0, .left, 13),  -- state 118
   some (0, .right, 110), some (0, .left, 8),  -- state 119
   some (0, .right, 139), some (1, .right, 105),  -- state 120
   some (0, .right, 140), some (1, .right, 137),  -- state 121
   some (0, .right, 136), some (1, .right, 141),  -- state 122
   some (0, .right, 142), some (1, .right, 128),  -- state 123
   some (0, .right, 109), some (1, .right, 109),  -- state 124
   some (0, .right, 143), some (1, .right, 144),  -- state 125
   some (0, .right, 105), some (1, .right, 104),  -- state 126
   some (0, .right, 99), some (1, .right, 124),  -- state 127
   some (0, .right, 127), some (1, .right, 99),  -- state 128
   some (0, .right, 64), some (1, .right, 109),  -- state 129
   some (0, .right, 145), some (1, .right, 33),  -- state 130
   some (0, .right, 51), some (1, .right, 139),  -- state 131
   some (0, .right, 63), some (1, .right, 146),  -- state 132
   some (0, .right, 147), some (1, .right, 148),  -- state 133
   some (0, .right, 149), some (1, .right, 150),  -- state 134
   some (0, .left, 36), some (0, .right, 49),  -- state 135
   some (0, .right, 151), some (1, .right, 152),  -- state 136
   some (0, .right, 55), some (1, .right, 140),  -- state 137
   some (0, .right, 86), some (1, .right, 151),  -- state 138
   some (0, .right, 43), some (1, .right, 153),  -- state 139
   some (0, .right, 135), some (1, .left, 70),  -- state 140
   some (0, .right, 55), some (1, .right, 154),  -- state 141
   some (0, .right, 155), some (1, .right, 156),  -- state 142
   some (0, .right, 157), some (1, .right, 158),  -- state 143
   some (0, .left, 159), some (1, .right, 160),  -- state 144
   some (0, .right, 45), some (1, .left, 138),  -- state 145
   some (0, .right, 99), some (1, .right, 161),  -- state 146
   some (0, .right, 144), some (1, .right, 134),  -- state 147
   some (0, .right, 111), some (1, .right, 51),  -- state 148
   some (0, .right, 156), some (1, .right, 162),  -- state 149
   some (0, .right, 80), some (1, .right, 118),  -- state 150
   some (0, .right, 91), some (1, .right, 88),  -- state 151
   some (0, .left, 52), some (1, .right, 163),  -- state 152
   some (0, .right, 152), some (0, .left, 12),  -- state 153
   some (0, .right, 164), some (0, .left, 12),  -- state 154
   some (0, .right, 105), some (1, .right, 61),  -- state 155
   some (0, .right, 99), some (1, .left, 103),  -- state 156
   some (0, .right, 61), some (1, .right, 83),  -- state 157
   some (0, .right, 165), some (1, .right, 166),  -- state 158
   some (0, .right, 127), some (1, .right, 167),  -- state 159
   some (0, .right, 61), some (1, .right, 104),  -- state 160
   some (0, .right, 81), some (1, .right, 126),  -- state 161
   some (0, .right, 168), some (1, .right, 169),  -- state 162
   some (0, .right, 52), some (1, .left, 39),  -- state 163
   some (0, .right, 124), some (1, .right, 124),  -- state 164
   some (0, .right, 84), some (1, .right, 156),  -- state 165
   some (0, .right, 170), some (1, .right, 156),  -- state 166
   some (0, .right, 114), some (1, .right, 171),  -- state 167
   some (0, .right, 99), some (1, .right, 172),  -- state 168
   some (0, .right, 173), some (1, .right, 174),  -- state 169
   some (0, .right, 104), some (1, .right, 61),  -- state 170
   some (0, .right, 102), some (1, .right, 175),  -- state 171
   some (0, .right, 165), some (1, .right, 176),  -- state 172
   some (0, .right, 177), some (1, .right, 178),  -- state 173
   some (0, .right, 179), some (1, .right, 180),  -- state 174
   some (0, .right, 181), some (1, .right, 104),  -- state 175
   some (0, .right, 124), some (1, .right, 166),  -- state 176
   some (0, .right, 182), some (1, .right, 183),  -- state 177
   some (0, .left, 184), some (1, .right, 185),  -- state 178
   some (0, .left, 186), some (1, .left, 83),  -- state 179
   some (0, .right, 178), some (1, .right, 145),  -- state 180
   some (0, .right, 82), some (1, .right, 178),  -- state 181
   some (0, .right, 187), some (1, .right, 159),  -- state 182
   some (0, .right, 186), some (1, .right, 188),  -- state 183
   some (0, .right, 179), some (1, .right, 189),  -- state 184
   some (0, .right, 82), some (1, .right, 99),  -- state 185
   some (0, .right, 168), some (1, .right, 82),  -- state 186
   some (0, .right, 124), some (1, .right, 179),  -- state 187
   some (0, .right, 128), some (1, .right, 190),  -- state 188
   some (0, .right, 179), some (1, .right, 191),  -- state 189
   some (0, .right, 192), some (1, .right, 184),  -- state 190
   some (0, .right, 193), some (1, .right, 194),  -- state 191
   some (0, .right, 195), some (1, .right, 196),  -- state 192
   some (0, .right, 185), some (1, .right, 178),  -- state 193
   some (0, .right, 197), some (1, .right, 193),  -- state 194
   some (0, .right, 198), some (1, .right, 181),  -- state 195
   some (0, .right, 142), some (1, .right, 199),  -- state 196
   some (0, .right, 179), some (1, .right, 200),  -- state 197
   some (0, .right, 101), some (1, .right, 201),  -- state 198
   some (0, .right, 202), some (1, .right, 203),  -- state 199
   some (0, .right, 204), some (1, .right, 204),  -- state 200
   some (0, .right, 179), some (1, .right, 205),  -- state 201
   some (0, .right, 100), some (1, .right, 206),  -- state 202
   some (0, .right, 207), some (1, .right, 194),  -- state 203
   some (0, .right, 160), some (1, .left, 208),  -- state 204
   some (0, .right, 64), some (1, .right, 209),  -- state 205
   some (0, .right, 170), some (1, .right, 204),  -- state 206
   some (0, .right, 126), some (1, .right, 210),  -- state 207
   some (0, .right, 144), some (1, .right, 165),  -- state 208
   some (0, .right, 102), some (1, .right, 64),  -- state 209
   some (0, .right, 126), some (1, .right, 158),  -- state 210
   none, none]  -- state 211

/-- **The transcription agrees with the published file.** -/
theorem k211Std_parse : parseTM k211File = some k211Std := by
  decide +kernel

/-- **K211 as a Mathlib TM0 table**: `3 · 212 = 636` states (`stdToTM0`), two symbols, start state
`0`, blank `0`. It is run on the blank tape, so the input symbols are irrelevant (all `0`). -/
def zfTable : UnivTable :=
  mkTable 636 2 (stdToTM0 212 2 k211Std) 0 0 0
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)

/-- **K211 halts (on the blank tape) iff the two explicit quivers are mutation equivalent.**
With the external theorem "K211 halts ⟺ ZFC ⊢ ⊥" (see the module docstring), the two quivers are
mutation equivalent iff ZFC is inconsistent. -/
theorem zf_halts_iff :
    zfTable.Halts [] ↔ MutEquiv (srcQuiver zfTable) (tgtQuiver zfTable []) :=
  halts_iff_mutEquiv' zfTable [] (by simp)

/-- All sizes of the instance of K211. -/
theorem zfTable_sizes :
    sizesDef zfTable = ⟨636, 2, 1277, 5730, 5734, 22922, 262972656, 1106473906422867260⟩ := by
  rw [sizes_spec]; rfl

/-- **The exact size of the two quivers of `zf_halts_iff`** (`N × N` matrices). -/
theorem zfTable_N : NT (presRels (simMachine zfTable)) = 1106473906422867260 := by
  rw [NT_eq, mT_eq, presRels_length, quads_length]; rfl

/-! ## K215 -/

/-- The 431 lines of `k215.tm` (dense table, SHA-256 `fdbcef08…0090`), verbatim: 215 working states
`0 … 214`, two symbols, start state `0`, halt label `215`. -/
def k215File : List String :=
  ["#! start 0",
   "0 0 1 R 93",
   "0 1 1 R 0",
   "1 0 0 L 1",
   "1 1 1 L 2",
   "2 0 0 L 3",
   "2 1 1 L 2",
   "3 0 0 L 5",
   "3 1 1 L 2",
   "4 0 1 R 6",
   "4 1 0 L 4",
   "5 0 0 L 9",
   "5 1 1 L 2",
   "6 0 0 R 6",
   "6 1 0 R 10",
   "7 0 0 R 85",
   "7 1 1 R 195",
   "8 0 0 R 14",
   "8 1 1 R 13",
   "9 0 0 L 15",
   "9 1 1 L 2",
   "10 0 0 L 16",
   "10 1 0 R 10",
   "11 0 0 L 26",
   "11 1 1 R 113",
   "12 0 0 R 19",
   "12 1 1 R 20",
   "13 0 0 L 90",
   "13 1 1 L 31",
   "14 0 0 L 11",
   "14 1 0 R 22",
   "15 0 0 L 23",
   "15 1 1 L 2",
   "16 0 1 L 1",
   "16 1 0 L 1",
   "17 0 0 R 24",
   "17 1 0 R 32",
   "18 0 0 R 207",
   "18 1 1 R 206",
   "19 0 0 R 28",
   "19 1 1 R 29",
   "20 0 0 R 30",
   "20 1 1 R 31",
   "21 0 0 R 24",
   "21 1 0 R 60",
   "22 0 0 R 33",
   "22 1 1 R 22",
   "23 0 0 L 34",
   "23 1 1 L 2",
   "24 0 0 L 35",
   "24 1 0 R 0",
   "25 0 0 R 36",
   "25 1 1 R 25",
   "26 0 0 R 37",
   "26 1 1 R 38",
   "27 0 0 R 39",
   "27 1 0 L 40",
   "28 0 0 R 41",
   "28 1 1 R 42",
   "29 0 0 R 43",
   "29 1 1 R 44",
   "30 0 0 R 45",
   "30 1 1 R 46",
   "31 0 0 R 21",
   "31 1 1 R 47",
   "32 0 0 R 48",
   "32 1 1 R 32",
   "33 0 0 R 32",
   "33 1 1 R 33",
   "34 0 0 L 50",
   "34 1 1 L 2",
   "35 0 1 R 35",
   "35 1 1 L 1",
   "36 0 0 R 51",
   "36 1 1 R 36",
   "37 0 0 R 17",
   "37 1 1 R 115",
   "38 0 0 R 13",
   "38 1 1 R 53",
   "39 0 0 L 11",
   "39 1 0 R 36",
   "40 0 0 L 4",
   "40 1 1 L 54",
   "41 0 0 R 24",
   "41 1 0 R 25",
   "42 0 0 R 13",
   "42 1 0 L 16",
   "43 0 0 R 56",
   "43 1 1 R 57",
   "44 0 0 R 58",
   "44 1 1 R 59",
   "45 0 0 R 24",
   "45 1 0 R 55",
   "46 0 0 R 61",
   "46 1 1 R 62",
   "47 0 0 R 63",
   "47 1 0 L 16",
   "48 0 0 R 25",
   "48 1 1 R 48",
   "49 0 0 L 35",
   "49 1 0 R 64",
   "50 0 0 L 75",
   "50 1 1 L 2",
   "51 0 0 R 16",
   "51 1 1 R 51",
   "52 0 0 R 149",
   "52 1 1 R 145",
   "53 0 0 R 68",
   "53 1 1 R 69",
   "54 0 0 L 40",
   "54 1 1 L 54",
   "55 0 0 R 22",
   "55 1 1 R 55",
   "56 0 0 L 11",
   "56 1 0 R 51",
   "57 0 0 R 61",
   "57 1 0 L 16",
   "58 0 0 R 70",
   "58 1 1 R 71",
   "59 0 0 R 62",
   "59 1 1 R 72",
   "60 0 0 R 55",
   "60 1 1 R 60",
   "61 0 0 R 49",
   "61 1 0 R 25",
   "62 0 0 L 28",
   "62 1 1 L 73",
   "63 0 0 L 119",
   "63 1 1 L 30",
   "64 0 0 R 74",
   "64 1 1 R 64",
   "65 0 0 R 98",
   "65 1 1 R 152",
   "66 0 1 R 189",
   "66 1 1 L 54",
   "67 0 0 R 146",
   "67 1 1 R 147",
   "68 0 0 R 77",
   "68 1 1 R 215",
   "69 0 0 L 202",
   "69 1 1 R 31",
   "70 0 0 R 41",
   "70 1 1 R 63",
   "71 0 0 L 90",
   "71 1 1 R 79",
   "72 0 0 R 56",
   "72 1 1 L 80",
   "73 0 0 R 81",
   "73 1 1 R 82",
   "74 0 1 R 0",
   "74 1 1 R 64",
   "75 0 0 R 75",
   "75 1 1 R 83",
   "76 0 0 L 147",
   "76 1 1 L 143",
   "77 0 0 R 86",
   "77 1 1 R 87",
   "78 0 0 R 99",
   "78 1 1 R 212",
   "79 0 0 R 90",
   "79 1 1 L 134",
   "80 0 0 L 109",
   "80 1 1 R 57",
   "81 0 0 R 49",
   "81 1 0 R 33",
   "82 0 0 R 92",
   "82 1 0 L 42",
   "83 0 0 R 94",
   "83 1 1 R 203",
   "84 0 0 R 97",
   "84 1 1 R 12",
   "85 0 0 R 89",
   "85 1 1 R 98",
   "86 0 0 R 213",
   "86 1 1 R 21",
   "87 0 0 R 118",
   "87 1 1 R 101",
   "88 0 0 R 152",
   "88 1 1 R 114",
   "89 0 0 R 103",
   "89 1 1 R 104",
   "90 0 0 R 81",
   "90 1 1 R 80",
   "91 0 0 R 102",
   "91 1 1 R 201",
   "92 0 0 R 106",
   "92 1 1 R 107",
   "93 0 0 R 66",
   "93 1 0 R 0",
   "94 0 0 R 27",
   "94 1 1 R 108",
   "95 0 0 R 187",
   "95 1 0 L 214",
   "96 0 1 L 111",
   "96 1 1 L 96",
   "97 0 0 R 19",
   "97 1 1 R 112",
   "98 0 0 R 61",
   "98 1 1 R 61",
   "99 0 0 R 69",
   "99 1 1 R 137",
   "100 0 0 R 67",
   "100 1 1 R 194",
   "101 0 0 R 106",
   "101 1 0 L 214",
   "102 0 0 R 119",
   "102 1 1 R 120",
   "103 0 0 R 72",
   "103 1 1 R 59",
   "104 0 0 R 58",
   "104 1 1 R 121",
   "105 0 0 R 21",
   "105 1 1 R 122",
   "106 0 0 R 21",
   "106 1 0 L 10",
   "107 0 0 R 62",
   "107 1 1 R 42",
   "108 0 0 R 123",
   "108 1 1 R 8",
   "109 0 0 R 102",
   "109 1 1 R 124",
   "110 0 0 R 152",
   "110 1 1 R 191",
   "111 0 0 L 214",
   "111 1 0 L 96",
   "112 0 0 R 126",
   "112 1 1 R 105",
   "113 0 0 R 76",
   "113 1 1 R 178",
   "114 0 0 R 167",
   "114 1 1 R 185",
   "115 0 0 R 130",
   "115 1 0 L 214",
   "116 0 0 R 150",
   "116 1 1 R 148",
   "117 0 0 R 162",
   "117 1 1 R 206",
   "118 0 0 L 133",
   "118 1 0 L 1",
   "119 0 0 R 39",
   "119 1 1 R 73",
   "120 0 0 R 62",
   "120 1 1 R 134",
   "121 0 0 R 62",
   "121 1 1 R 135",
   "122 0 0 R 71",
   "122 1 0 L 16",
   "123 0 0 R 14",
   "123 1 1 R 134",
   "124 0 0 R 21",
   "124 1 1 R 136",
   "125 0 0 R 149",
   "125 1 1 R 182",
   "126 0 0 R 139",
   "126 1 1 L 20",
   "127 0 0 R 132",
   "127 1 1 R 184",
   "128 0 0 R 210",
   "128 1 1 R 174",
   "129 0 0 R 76",
   "129 1 1 R 180",
   "130 0 0 R 158",
   "130 1 1 R 12",
   "131 0 0 R 209",
   "131 1 1 R 159",
   "132 0 0 R 12",
   "132 1 1 R 143",
   "133 0 0 R 30",
   "133 1 1 R 70",
   "134 0 0 R 39",
   "134 1 1 L 126",
   "135 0 0 R 155",
   "135 1 0 L 16",
   "136 0 0 R 156",
   "136 1 0 L 16",
   "137 0 0 R 89",
   "137 1 1 R 138",
   "138 0 0 R 202",
   "138 1 1 R 142",
   "139 0 0 R 24",
   "139 1 0 R 48",
   "140 0 0 R 142",
   "140 1 1 R 184",
   "141 0 0 R 78",
   "141 1 1 R 95",
   "142 0 0 R 97",
   "142 1 1 R 161",
   "143 0 0 R 179",
   "143 1 1 R 168",
   "144 0 0 R 12",
   "144 1 1 R 161",
   "145 0 0 R 89",
   "145 1 1 L 168",
   "146 0 0 R 89",
   "146 1 1 R 160",
   "147 0 0 L 154",
   "147 1 1 L 165",
   "148 0 0 R 85",
   "148 1 1 R 89",
   "149 0 0 R 161",
   "149 1 1 R 12",
   "150 0 0 R 84",
   "150 1 1 R 145",
   "151 0 0 R 166",
   "151 1 1 R 170",
   "152 0 0 L 67",
   "152 1 1 L 143",
   "153 0 0 R 150",
   "153 1 1 R 208",
   "154 0 0 R 161",
   "154 1 1 R 116",
   "155 0 0 R 98",
   "155 1 1 R 98",
   "156 0 0 R 49",
   "156 1 0 R 32",
   "157 0 0 R 169",
   "157 1 0 L 214",
   "158 0 0 R 17",
   "158 1 1 R 157",
   "159 0 0 L 192",
   "159 1 1 R 97",
   "160 0 0 R 170",
   "160 1 1 R 183",
   "161 0 0 R 19",
   "161 1 1 R 173",
   "162 0 0 R 177",
   "162 1 1 R 167",
   "163 0 0 R 161",
   "163 1 1 R 97",
   "164 0 0 R 127",
   "164 1 1 R 166",
   "165 0 0 R 98",
   "165 1 1 R 164",
   "166 0 0 L 7",
   "166 1 1 R 144",
   "167 0 0 L 110",
   "167 1 1 R 177",
   "168 0 0 R 148",
   "168 1 1 R 176",
   "169 0 0 R 11",
   "169 1 1 R 131",
   "170 0 0 R 163",
   "170 1 1 R 145",
   "171 0 0 R 193",
   "171 1 1 R 167",
   "172 0 0 R 182",
   "172 1 1 R 182",
   "173 0 0 R 185",
   "173 1 1 R 124",
   "174 0 0 R 147",
   "174 1 1 R 167",
   "175 0 0 R 171",
   "175 1 1 R 88",
   "176 0 0 R 76",
   "176 1 1 R 61",
   "177 0 0 R 147",
   "177 1 1 R 89",
   "178 0 0 R 163",
   "178 1 1 R 141",
   "179 0 0 R 142",
   "179 1 1 R 85",
   "180 0 0 R 179",
   "180 1 1 R 76",
   "181 0 0 R 146",
   "181 1 1 R 175",
   "182 0 0 R 144",
   "182 1 1 L 151",
   "183 0 0 R 98",
   "183 1 1 R 52",
   "184 0 0 R 170",
   "184 1 1 R 52",
   "185 0 0 R 17",
   "185 1 1 L 133",
   "186 0 0 R 145",
   "186 1 1 R 181",
   "187 0 0 R 77",
   "187 1 1 R 118",
   "188 0 0 R 107",
   "188 1 1 R 126",
   "189 0 1 L 40",
   "189 1 1 L 111",
   "190 0 0 R 174",
   "190 1 1 R 161",
   "191 0 0 R 152",
   "191 1 1 R 117",
   "192 0 0 R 186",
   "192 1 1 R 187",
   "193 0 0 R 197",
   "193 1 1 R 100",
   "194 0 0 R 148",
   "194 1 1 R 204",
   "195 0 0 R 159",
   "195 1 1 R 196",
   "196 0 0 R 179",
   "196 1 1 R 190",
   "197 0 0 R 65",
   "197 1 1 R 7",
   "198 0 0 R 152",
   "198 1 1 R 129",
   "199 0 0 R 166",
   "199 1 1 R 192",
   "200 0 0 R 154",
   "200 1 1 R 125",
   "201 0 0 R 105",
   "201 1 1 R 97",
   "202 0 0 R 91",
   "202 1 1 R 89",
   "203 0 0 R 109",
   "203 1 1 R 26",
   "204 0 0 R 211",
   "204 1 1 R 110",
   "205 0 0 R 152",
   "205 1 1 R 172",
   "206 0 0 R 205",
   "206 1 1 R 162",
   "207 0 0 R 142",
   "207 1 1 R 140",
   "208 0 0 R 200",
   "208 1 1 R 18",
   "209 0 0 R 202",
   "209 1 1 R 28",
   "210 0 0 R 165",
   "210 1 1 R 198",
   "211 0 0 R 128",
   "211 1 1 R 153",
   "212 0 0 R 199",
   "212 1 1 R 188",
   "213 0 0 R 45",
   "213 1 1 R 101",
   "214 0 0 L 4",
   "214 1 0 L 214"]

/-- K215 as a standard machine; state `215` is the halt label. -/
def k215Std : List StdEntry :=
  [some (1, .right, 93), some (1, .right, 0),  -- state 0
   some (0, .left, 1), some (1, .left, 2),  -- state 1
   some (0, .left, 3), some (1, .left, 2),  -- state 2
   some (0, .left, 5), some (1, .left, 2),  -- state 3
   some (1, .right, 6), some (0, .left, 4),  -- state 4
   some (0, .left, 9), some (1, .left, 2),  -- state 5
   some (0, .right, 6), some (0, .right, 10),  -- state 6
   some (0, .right, 85), some (1, .right, 195),  -- state 7
   some (0, .right, 14), some (1, .right, 13),  -- state 8
   some (0, .left, 15), some (1, .left, 2),  -- state 9
   some (0, .left, 16), some (0, .right, 10),  -- state 10
   some (0, .left, 26), some (1, .right, 113),  -- state 11
   some (0, .right, 19), some (1, .right, 20),  -- state 12
   some (0, .left, 90), some (1, .left, 31),  -- state 13
   some (0, .left, 11), some (0, .right, 22),  -- state 14
   some (0, .left, 23), some (1, .left, 2),  -- state 15
   some (1, .left, 1), some (0, .left, 1),  -- state 16
   some (0, .right, 24), some (0, .right, 32),  -- state 17
   some (0, .right, 207), some (1, .right, 206),  -- state 18
   some (0, .right, 28), some (1, .right, 29),  -- state 19
   some (0, .right, 30), some (1, .right, 31),  -- state 20
   some (0, .right, 24), some (0, .right, 60),  -- state 21
   some (0, .right, 33), some (1, .right, 22),  -- state 22
   some (0, .left, 34), some (1, .left, 2),  -- state 23
   some (0, .left, 35), some (0, .right, 0),  -- state 24
   some (0, .right, 36), some (1, .right, 25),  -- state 25
   some (0, .right, 37), some (1, .right, 38),  -- state 26
   some (0, .right, 39), some (0, .left, 40),  -- state 27
   some (0, .right, 41), some (1, .right, 42),  -- state 28
   some (0, .right, 43), some (1, .right, 44),  -- state 29
   some (0, .right, 45), some (1, .right, 46),  -- state 30
   some (0, .right, 21), some (1, .right, 47),  -- state 31
   some (0, .right, 48), some (1, .right, 32),  -- state 32
   some (0, .right, 32), some (1, .right, 33),  -- state 33
   some (0, .left, 50), some (1, .left, 2),  -- state 34
   some (1, .right, 35), some (1, .left, 1),  -- state 35
   some (0, .right, 51), some (1, .right, 36),  -- state 36
   some (0, .right, 17), some (1, .right, 115),  -- state 37
   some (0, .right, 13), some (1, .right, 53),  -- state 38
   some (0, .left, 11), some (0, .right, 36),  -- state 39
   some (0, .left, 4), some (1, .left, 54),  -- state 40
   some (0, .right, 24), some (0, .right, 25),  -- state 41
   some (0, .right, 13), some (0, .left, 16),  -- state 42
   some (0, .right, 56), some (1, .right, 57),  -- state 43
   some (0, .right, 58), some (1, .right, 59),  -- state 44
   some (0, .right, 24), some (0, .right, 55),  -- state 45
   some (0, .right, 61), some (1, .right, 62),  -- state 46
   some (0, .right, 63), some (0, .left, 16),  -- state 47
   some (0, .right, 25), some (1, .right, 48),  -- state 48
   some (0, .left, 35), some (0, .right, 64),  -- state 49
   some (0, .left, 75), some (1, .left, 2),  -- state 50
   some (0, .right, 16), some (1, .right, 51),  -- state 51
   some (0, .right, 149), some (1, .right, 145),  -- state 52
   some (0, .right, 68), some (1, .right, 69),  -- state 53
   some (0, .left, 40), some (1, .left, 54),  -- state 54
   some (0, .right, 22), some (1, .right, 55),  -- state 55
   some (0, .left, 11), some (0, .right, 51),  -- state 56
   some (0, .right, 61), some (0, .left, 16),  -- state 57
   some (0, .right, 70), some (1, .right, 71),  -- state 58
   some (0, .right, 62), some (1, .right, 72),  -- state 59
   some (0, .right, 55), some (1, .right, 60),  -- state 60
   some (0, .right, 49), some (0, .right, 25),  -- state 61
   some (0, .left, 28), some (1, .left, 73),  -- state 62
   some (0, .left, 119), some (1, .left, 30),  -- state 63
   some (0, .right, 74), some (1, .right, 64),  -- state 64
   some (0, .right, 98), some (1, .right, 152),  -- state 65
   some (1, .right, 189), some (1, .left, 54),  -- state 66
   some (0, .right, 146), some (1, .right, 147),  -- state 67
   some (0, .right, 77), some (1, .right, 215),  -- state 68
   some (0, .left, 202), some (1, .right, 31),  -- state 69
   some (0, .right, 41), some (1, .right, 63),  -- state 70
   some (0, .left, 90), some (1, .right, 79),  -- state 71
   some (0, .right, 56), some (1, .left, 80),  -- state 72
   some (0, .right, 81), some (1, .right, 82),  -- state 73
   some (1, .right, 0), some (1, .right, 64),  -- state 74
   some (0, .right, 75), some (1, .right, 83),  -- state 75
   some (0, .left, 147), some (1, .left, 143),  -- state 76
   some (0, .right, 86), some (1, .right, 87),  -- state 77
   some (0, .right, 99), some (1, .right, 212),  -- state 78
   some (0, .right, 90), some (1, .left, 134),  -- state 79
   some (0, .left, 109), some (1, .right, 57),  -- state 80
   some (0, .right, 49), some (0, .right, 33),  -- state 81
   some (0, .right, 92), some (0, .left, 42),  -- state 82
   some (0, .right, 94), some (1, .right, 203),  -- state 83
   some (0, .right, 97), some (1, .right, 12),  -- state 84
   some (0, .right, 89), some (1, .right, 98),  -- state 85
   some (0, .right, 213), some (1, .right, 21),  -- state 86
   some (0, .right, 118), some (1, .right, 101),  -- state 87
   some (0, .right, 152), some (1, .right, 114),  -- state 88
   some (0, .right, 103), some (1, .right, 104),  -- state 89
   some (0, .right, 81), some (1, .right, 80),  -- state 90
   some (0, .right, 102), some (1, .right, 201),  -- state 91
   some (0, .right, 106), some (1, .right, 107),  -- state 92
   some (0, .right, 66), some (0, .right, 0),  -- state 93
   some (0, .right, 27), some (1, .right, 108),  -- state 94
   some (0, .right, 187), some (0, .left, 214),  -- state 95
   some (1, .left, 111), some (1, .left, 96),  -- state 96
   some (0, .right, 19), some (1, .right, 112),  -- state 97
   some (0, .right, 61), some (1, .right, 61),  -- state 98
   some (0, .right, 69), some (1, .right, 137),  -- state 99
   some (0, .right, 67), some (1, .right, 194),  -- state 100
   some (0, .right, 106), some (0, .left, 214),  -- state 101
   some (0, .right, 119), some (1, .right, 120),  -- state 102
   some (0, .right, 72), some (1, .right, 59),  -- state 103
   some (0, .right, 58), some (1, .right, 121),  -- state 104
   some (0, .right, 21), some (1, .right, 122),  -- state 105
   some (0, .right, 21), some (0, .left, 10),  -- state 106
   some (0, .right, 62), some (1, .right, 42),  -- state 107
   some (0, .right, 123), some (1, .right, 8),  -- state 108
   some (0, .right, 102), some (1, .right, 124),  -- state 109
   some (0, .right, 152), some (1, .right, 191),  -- state 110
   some (0, .left, 214), some (0, .left, 96),  -- state 111
   some (0, .right, 126), some (1, .right, 105),  -- state 112
   some (0, .right, 76), some (1, .right, 178),  -- state 113
   some (0, .right, 167), some (1, .right, 185),  -- state 114
   some (0, .right, 130), some (0, .left, 214),  -- state 115
   some (0, .right, 150), some (1, .right, 148),  -- state 116
   some (0, .right, 162), some (1, .right, 206),  -- state 117
   some (0, .left, 133), some (0, .left, 1),  -- state 118
   some (0, .right, 39), some (1, .right, 73),  -- state 119
   some (0, .right, 62), some (1, .right, 134),  -- state 120
   some (0, .right, 62), some (1, .right, 135),  -- state 121
   some (0, .right, 71), some (0, .left, 16),  -- state 122
   some (0, .right, 14), some (1, .right, 134),  -- state 123
   some (0, .right, 21), some (1, .right, 136),  -- state 124
   some (0, .right, 149), some (1, .right, 182),  -- state 125
   some (0, .right, 139), some (1, .left, 20),  -- state 126
   some (0, .right, 132), some (1, .right, 184),  -- state 127
   some (0, .right, 210), some (1, .right, 174),  -- state 128
   some (0, .right, 76), some (1, .right, 180),  -- state 129
   some (0, .right, 158), some (1, .right, 12),  -- state 130
   some (0, .right, 209), some (1, .right, 159),  -- state 131
   some (0, .right, 12), some (1, .right, 143),  -- state 132
   some (0, .right, 30), some (1, .right, 70),  -- state 133
   some (0, .right, 39), some (1, .left, 126),  -- state 134
   some (0, .right, 155), some (0, .left, 16),  -- state 135
   some (0, .right, 156), some (0, .left, 16),  -- state 136
   some (0, .right, 89), some (1, .right, 138),  -- state 137
   some (0, .right, 202), some (1, .right, 142),  -- state 138
   some (0, .right, 24), some (0, .right, 48),  -- state 139
   some (0, .right, 142), some (1, .right, 184),  -- state 140
   some (0, .right, 78), some (1, .right, 95),  -- state 141
   some (0, .right, 97), some (1, .right, 161),  -- state 142
   some (0, .right, 179), some (1, .right, 168),  -- state 143
   some (0, .right, 12), some (1, .right, 161),  -- state 144
   some (0, .right, 89), some (1, .left, 168),  -- state 145
   some (0, .right, 89), some (1, .right, 160),  -- state 146
   some (0, .left, 154), some (1, .left, 165),  -- state 147
   some (0, .right, 85), some (1, .right, 89),  -- state 148
   some (0, .right, 161), some (1, .right, 12),  -- state 149
   some (0, .right, 84), some (1, .right, 145),  -- state 150
   some (0, .right, 166), some (1, .right, 170),  -- state 151
   some (0, .left, 67), some (1, .left, 143),  -- state 152
   some (0, .right, 150), some (1, .right, 208),  -- state 153
   some (0, .right, 161), some (1, .right, 116),  -- state 154
   some (0, .right, 98), some (1, .right, 98),  -- state 155
   some (0, .right, 49), some (0, .right, 32),  -- state 156
   some (0, .right, 169), some (0, .left, 214),  -- state 157
   some (0, .right, 17), some (1, .right, 157),  -- state 158
   some (0, .left, 192), some (1, .right, 97),  -- state 159
   some (0, .right, 170), some (1, .right, 183),  -- state 160
   some (0, .right, 19), some (1, .right, 173),  -- state 161
   some (0, .right, 177), some (1, .right, 167),  -- state 162
   some (0, .right, 161), some (1, .right, 97),  -- state 163
   some (0, .right, 127), some (1, .right, 166),  -- state 164
   some (0, .right, 98), some (1, .right, 164),  -- state 165
   some (0, .left, 7), some (1, .right, 144),  -- state 166
   some (0, .left, 110), some (1, .right, 177),  -- state 167
   some (0, .right, 148), some (1, .right, 176),  -- state 168
   some (0, .right, 11), some (1, .right, 131),  -- state 169
   some (0, .right, 163), some (1, .right, 145),  -- state 170
   some (0, .right, 193), some (1, .right, 167),  -- state 171
   some (0, .right, 182), some (1, .right, 182),  -- state 172
   some (0, .right, 185), some (1, .right, 124),  -- state 173
   some (0, .right, 147), some (1, .right, 167),  -- state 174
   some (0, .right, 171), some (1, .right, 88),  -- state 175
   some (0, .right, 76), some (1, .right, 61),  -- state 176
   some (0, .right, 147), some (1, .right, 89),  -- state 177
   some (0, .right, 163), some (1, .right, 141),  -- state 178
   some (0, .right, 142), some (1, .right, 85),  -- state 179
   some (0, .right, 179), some (1, .right, 76),  -- state 180
   some (0, .right, 146), some (1, .right, 175),  -- state 181
   some (0, .right, 144), some (1, .left, 151),  -- state 182
   some (0, .right, 98), some (1, .right, 52),  -- state 183
   some (0, .right, 170), some (1, .right, 52),  -- state 184
   some (0, .right, 17), some (1, .left, 133),  -- state 185
   some (0, .right, 145), some (1, .right, 181),  -- state 186
   some (0, .right, 77), some (1, .right, 118),  -- state 187
   some (0, .right, 107), some (1, .right, 126),  -- state 188
   some (1, .left, 40), some (1, .left, 111),  -- state 189
   some (0, .right, 174), some (1, .right, 161),  -- state 190
   some (0, .right, 152), some (1, .right, 117),  -- state 191
   some (0, .right, 186), some (1, .right, 187),  -- state 192
   some (0, .right, 197), some (1, .right, 100),  -- state 193
   some (0, .right, 148), some (1, .right, 204),  -- state 194
   some (0, .right, 159), some (1, .right, 196),  -- state 195
   some (0, .right, 179), some (1, .right, 190),  -- state 196
   some (0, .right, 65), some (1, .right, 7),  -- state 197
   some (0, .right, 152), some (1, .right, 129),  -- state 198
   some (0, .right, 166), some (1, .right, 192),  -- state 199
   some (0, .right, 154), some (1, .right, 125),  -- state 200
   some (0, .right, 105), some (1, .right, 97),  -- state 201
   some (0, .right, 91), some (1, .right, 89),  -- state 202
   some (0, .right, 109), some (1, .right, 26),  -- state 203
   some (0, .right, 211), some (1, .right, 110),  -- state 204
   some (0, .right, 152), some (1, .right, 172),  -- state 205
   some (0, .right, 205), some (1, .right, 162),  -- state 206
   some (0, .right, 142), some (1, .right, 140),  -- state 207
   some (0, .right, 200), some (1, .right, 18),  -- state 208
   some (0, .right, 202), some (1, .right, 28),  -- state 209
   some (0, .right, 165), some (1, .right, 198),  -- state 210
   some (0, .right, 128), some (1, .right, 153),  -- state 211
   some (0, .right, 199), some (1, .right, 188),  -- state 212
   some (0, .right, 45), some (1, .right, 101),  -- state 213
   some (0, .left, 4), some (0, .left, 214),  -- state 214
   none, none]  -- state 215

theorem k215Std_parse : parseTM k215File = some k215Std := by
  decide +kernel

/-- K215 as a Mathlib TM0 table: `3 · 216 = 648` states. -/
def zfTable215 : UnivTable :=
  mkTable 648 2 (stdToTM0 216 2 k215Std) 0 0 0
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)

/-- K215 halts (on the blank tape) iff its two explicit quivers are mutation equivalent. -/
theorem zf215_halts_iff :
    zfTable215.Halts [] ↔ MutEquiv (srcQuiver zfTable215) (tgtQuiver zfTable215 []) :=
  halts_iff_mutEquiv' zfTable215 [] (by simp)

theorem zfTable215_sizes :
    sizesDef zfTable215 = ⟨648, 2, 1301, 5838, 5842, 23354, 272973240, 1192230258481367372⟩ := by
  rw [sizes_spec]; rfl

theorem zfTable215_N : NT (presRels (simMachine zfTable215)) = 1192230258481367372 := by
  rw [NT_eq, mT_eq, presRels_length, quads_length]; rfl

/- Closed forms (instant):
`{ nQ := 636, nS := 2, M := 1277, quads := 5730, nbGens := 5734, nRels := 22922, mT := 262972656,
   N := 1106473906422867260 }`
`{ nQ := 648, nS := 2, M := 1301, quads := 5838, nbGens := 5842, nRels := 23354, mT := 272973240,
   N := 1192230258481367372 }` -/

end Exec
