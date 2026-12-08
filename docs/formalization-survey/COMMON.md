# Rules for every formalization-survey agent (read fully before starting)

You are one of up to five agents working **in parallel in the same repository**
(`/home/bepis/math/quiver-mutation`). A coordinator (the main session) reviews your work and commits it.
The survey that defines all tasks is `docs/formalization-survey/REPORT.md`; the queue is `QUEUE.md`.

## Environment
- Lean project: `lean/` (Lean 4.30.0-rc2 + Mathlib 2f9133a, already fully built). Toolchain:
  `export PATH=/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin:$PATH` (there is no `~/.elan`; ignore the
  PATH line in `lean/README.md`).
- Build only your own modules: `cd /home/bepis/math/quiver-mutation/lean && lake build QuiverMutation.<Dir>.<File>`
  (Lake builds the imports). `lake env lean File.lean` ignores the package option `autoImplicit=false`, so
  always confirm with `lake build` before reporting.
- In Bash, plain `ls`, `grep`, `find` are broken shell functions: always write `command ls`, `command grep`,
  `command find`. Never use `pkill -f`/`pgrep -f` patterns (they kill your own shell); kill by explicit PID.
- Heavy commands (> 2 min) must run in the background (Bash `run_in_background`), then wait for them.
- The machine has 64 cores and ~1 TB RAM.
- Papers: `docs/papers/<name>/` (git-ignored; README + `fetch.sh`). You may download further arXiv sources/PDFs
  into a new `docs/papers/<name>/` folder. `pdftotext`: `nix shell` does NOT work here; prefer arXiv LaTeX sources.

## Hard rules
1. **Do NOT read conversation logs or transcripts**: no `~/.claude/**/*.jsonl`, nothing under `/tmp/claude-*`,
   no `*.output` task files. Work from project files only.
2. **Parallel safety.** Create new files only inside your assigned directory `lean/QuiverMutation/<YourDir>/`
   and your assigned docs folder. Do **not** edit any existing file outside them (other agents are building
   against those files). If you truly need an upstream change, write the exact proposed edit in your journal and
   send it to the coordinator (`SendMessage` to `main`); continue with a local copy/wrapper meanwhile.
3. **No git state changes**: no `git add/commit/stash/checkout/reset/mv/rm`. Read-only git (`log`, `show`,
   `diff`, `grep`) is fine. The coordinator commits.
4. **Zero axioms, no hypotheses.** No `sorry`, `admit`, `axiom`, `native_decide`, or `@[implemented_by]` tricks in
   proofs. Final theorems must be **unconditional**: no explicit unproved hypotheses (only hypotheses that are part
   of the problem statement, such as `IsSkew B`). Check every headline theorem with `#print axioms` (in a scratch
   file under your directory, e.g. `<YourDir>/CheckAxioms.lean`): only `propext`, `Classical.choice`,
   `Quot.sound` may appear. Numerical evidence never justifies a step.
   **No results relative to conjectures (user, 2026-12-07), in Lean OR in notes.** Never deliver "X follows from
   conjecture/claim Y" as a result. If your goal depends on an open or unproved statement, proving that statement
   is part of your task: prove the whole thing. Literature theorems may be used in notes only if they are proved
   (published) results, and in Lean only once formalized.
5. **Never delete files.** Retire unused files into `lean/old/<YourDir>/` (outside the build glob) — and only
   your own files.
6. **Faithful statements.** A theorem named after a literature result must state that result faithfully (cite
   paper + theorem number in the docstring). Do not weaken a goal silently; if the stated goal turns out false
   or needs a different formulation, stop and report to the coordinator with the evidence.
7. **Journal.** Keep `docs/formalization-survey/agents/<ID>.md` with sections *Goal*, *Current state*, *Plan*,
   *Log*. Update it **before** each significant step (the conversation can be auto-compacted; the journal is
   your memory). Write ideas down as soon as they form.
8. **Context economy.** Two agents died of context overflow. Read Lean files selectively (`command grep -n "^theorem\|^lemma\|^def"`, then only the declarations you need), keep build output filtered (`| command grep -i error | head`), and keep the journal current so a successor can resume.
9. **Think in moderate steps.** Avoid very long uninterrupted deliberation in a single response (there is a hard
   output limit per response); alternate thinking with writing/building/checking.
10. **Reuse before defining.** Search the library first. Core definitions: `Basic.lean` (`Mat`, `Vec`, `IsSkew`,
   `pos`, `mutate`, `mutateSeq`, `relabel`, `UpperLabelled`, `IsAcyclic`, `MutationAcyclic`), `ReflClass.lean`
   (`IsSinkOrSource`, `ReflStep`, `ReflEquiv`, `MutEquiv`, `CalderoKeller`), `Tang/GMat.lean` (general index type:
   `gmutate`, `GMutEquiv`, `Fmat`, `gmutate_eq_FT_mul_mul`, `Fmat_mul_self`, kernel transport), `ConnMut.lean`,
   `Coxeter.lean`/`Kac.lean`/`Weyl.lean` (Cartan form, roots), `ST/` (quiver representations, Ext¹, exceptional
   sequences, Hurwitz transitivity, Speyer–Thomas), `Unit*.lean` (Seven's quasi-Cartan companions),
   `GenSection.lean` (sections of ℤQ), `ClusterAlg.lean` (concrete cluster algebra with principal coefficients).
   Use `command grep -rn` over `lean/QuiverMutation`.
11. **No subagents.** Do not launch your own agents/subagents (the user caps concurrent agents; the coordinator
    schedules all of them). If you need parallel help, ask the coordinator.
12. **Messaging**: talk only to the coordinator, via `SendMessage` to `main`. Never use channel/broadcast tools
    (e.g. `message_channel`).
13. **Docs you may not edit**: the wiki, `RESULTS.md`, `PROGRESS.md`, `AXIOMS.md` (the coordinator updates them from
    your report).

## Final report (your last message)
- Headline theorems: Lean name, file, the statement in words, and `#print axioms` output.
- New files with line counts; build command that succeeds.
- What is NOT done (precisely), and any proposed upstream edits.
- Keep it under ~60 lines; details belong in your journal.
