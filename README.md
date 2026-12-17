# SpecVerifier

SpecVerifier checks natural-language specification documents for logical defects.
It checks the document, not a program.

An AI formalizes the specification directly in Lean 4 and proves each defect it finds.
Lean then checks every proof.

> **Status: research prototype.**

## How it works

1. **Formalize and prove (AI).**
   In a new Claude Code session, the `spec-lean` skill reads only the specification and its instructions, [`SKILL.md`](.claude/skills/spec-lean/SKILL.md).
   It writes `Spec.lean` and `findings.json`.
   - Each requirement becomes a Lean proposition, with an English rendering of the requirement above it.
   - Ambiguous or undefined points are not resolved: each reading becomes its own definition, or the unknown stays an argument.
   - `axiom` declarations and `native_decide` are not allowed.
2. **Check the proofs (Lean).**
   [`check_lean.py`](.claude/skills/spec-lean/check_lean.py) compiles `Spec.lean` with Lean 4.36.0.
   For every theorem claimed as proved, it checks that the theorem exists, does not use `sorry`, and uses no axiom beyond `propext`, `Quot.sound` and `Classical.choice`.
   A claim that fails is lowered to `unverified`.

The AI checks these properties for each related group of requirements:

| Property | A defect means |
|---|---|
| P1 consistency | no behavior satisfies all requirements |
| P2 conflict at a situation | at a concrete input, the applicable requirements cannot hold together |
| P3 missing condition | at a concrete input, no requirement decides the result |
| P4 non-unique result | requirements apply, but two different results satisfy them |
| P5 reading dependence | two readings of an unclear term give different results |
| P6 state and operation | an operation breaks an invariant, and that state is reachable |
| P7 totality of operations | some state and operation pair has no rule |
| P8 stated consequences | a consequence the text claims does not follow |

Every finding has one of four statuses:

| Status | Meaning |
|---|---|
| `proved` | Lean proof with no added assumption and no chosen reading |
| `conditional` | Lean proof that rests on a named assumption or reading |
| `unverified` | no proof, or the proof failed the Lean check |
| `undetermined` | could not be formalized or decided |

## Usage

Requirements: Claude Code (model claude-opus-5-5), Lean 4.36.0 (`lean` on `PATH` or in `~/.elan/bin`), Python 3.

1. Put the specification as `spec.md` in a new folder inside this repository.
2. Start a new Claude Code session in this repository, one that has not seen an answer key or earlier results for that specification.
3. Invoke the `spec-lean` skill and give it the folder.

The skill writes `Spec.lean` and `findings.json` in that folder, then runs the proof check, which writes `check/lean-check.json` and `check/findings-checked.json`.
To run the proof check by hand:

```sh
python3 .claude/skills/spec-lean/check_lean.py <folder with Spec.lean and findings.json>
```

## Limits

- Lean checks the proofs, not whether the Lean statements say what the text says.

## History

The earlier IR-based method (Spec IR, the Z3 engine, and methods B to D) was removed on 2026-12-17.
Its code, design documents and evaluation records are in the git history; the last commit that contains them is `f69d3b9`.
The plain AI review materials, the grading records, the evaluation records of the current method, the example specifications, the answer key and the first hand-written Lean prototype were removed on the same day; the last commit that contains them is `f36c44b`.

## Repository layout

| Path | Content |
|---|---|
| `.claude/skills/spec-lean/` | the skill: `SKILL.md` (instructions for the AI) and `check_lean.py` (proof checker) |
| `.claude/skills/lean-proof/` | Lean proof-writing skill |
| `lean-toolchain` | Lean version (4.36.0) for this repository |
