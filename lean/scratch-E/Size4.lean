def formula (nQ nS : Nat) : List (String × Nat) :=
  let M := nS + 2 * nQ + 3
  let n := (3 * nQ + 2) * (nS + 1)
  let k := n + 4
  let R := 4 * n + 2
  let mT := (4 + 2 * k) * (1 + R)
  let nK := mT * 2
  let nFr := nK + 2 * 2
  let NT := ((nK * 2 + nFr * nFr * 4) + nFr) + nFr * (2 * 3)
  [("M", M), ("quads", n), ("nbGens", k), ("|rels|", R), ("mT", mT), ("tangN", NT),
   ("digits(tangN)", (toString NT).length), ("maxRelLen~2M^2", 2 * M * M)]

#eval formula 3 2              -- toy
#eval formula 300 4            -- Collatz, hand-written TM0 (Q≈100 standard states, 4 symbols)
#eval formula 2244 2           -- ZF: 748-state 2-symbol TM (Riebel/O'Rear) → nQ = 3·748
#eval formula (385 * 1000) 1250   -- Collatz as ToPartrec (~1000 nodes)
#eval formula (385 * 2000) 1250   -- universal, low estimate
#eval formula (385 * 3500) 1250   -- universal, central estimate
#eval formula (385 * 6000) 1250   -- universal, high estimate
#eval formula 18 2             -- Antihydra (BB(6) cryptid): 6 standard states, 2 symbols → nQ = 18
#eval formula 600 6            -- Collatz cycle searcher, ~200 standard states, 6 symbols
#eval formula (385 * 167) 1250 -- the measured mulC-sized ToPartrec program
