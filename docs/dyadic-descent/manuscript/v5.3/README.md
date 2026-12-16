# Recognizing mutation-acyclic quivers — draft 5.3

Open **main.pdf** (30 pages). This is an AI-assisted working paper, not a refereed or formally verified proof. It treats skew-symmetric integer matrices with binary multiplicities. It does not claim a polynomial bound for producing a sequence of mutations.

## Follow one triangle

The cyclic triangle with edge multiplicities 2, 2m, 2m+2 requires m mutations to become acyclic. In contrast, its certificate in (1.3) consists of three columns with entries linear in m. Why do those columns certify anything? How can one find them without already knowing an acyclic representative?

- **pp. 1–4:** Check the distance argument and Proposition 2.4. In Example 2.6, try reducing the case m = 5 by hand using heights (1, −23, 19). The basis you find and the frame you need are inverse matrices. Even the signs need a Coxeter shift.
- **pp. 8–10:** Follow the same triangle through Examples 3.7, 4.3 and 4.4. The algorithm does not know the hand-chosen heights. One nullvector supplies an order; a different sign check tests that order. The small correction in the height formula decides which side of an integer quotient to use.
- **pp. 12–13:** Algorithms 5.5 and 5.7 specify the operations. In Example 5.8, read the heights by label, not by position. The first sweep is interrupted before it reaches its intended endpoint.
- **p. 28:** Remark 10.2 returns to general m and gives the compressed reduction. An exchange of columns is not a mutation of the quiver.

For two other tests of the method, see Example 7.4 (passing signs without a frame, p. 20) and Example 9.3 (a blocked insertion, p. 24). Sections 6–8 justify the spectral choices. Section 9 gives the semidefinite algorithm. Section 10 finishes the bit-cost proof. Appendix A gives an exact alternative to rounding. The proof in §8 retains the interval argument of draft 5.2.

## Rebuild and check

The archive includes the TeX sources, final PDF, and two vector diagrams. To regenerate the diagrams, check the worked examples, and typeset the paper, run in this directory:

```sh
python3 -I -B figures.py
python3 -I -B check_examples.py
tectonic main.tex
```

The Python programs use the standard library only. Leave assertions enabled. Tectonic may need to download its usual TeX resources on the first run; the diagrams are already included. The checker tests small exact calculations independently of the solver, including the distance for m = 1 through 10 and certificate identities for 201 values of m. It is neither a general decision program nor a verification of the proofs.
