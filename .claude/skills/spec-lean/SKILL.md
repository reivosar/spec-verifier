---
name: spec-lean
description: Use to check a natural-language specification (spec.md) for defects by formalizing it directly in Lean 4, proving each defect in Lean, and checking every proof claim with check_lean.py. Invoke it in a new conversation that has not seen an answer key or earlier results for that specification.
---

# Formalize a specification directly in Lean and prove its defects

## 1. Purpose

Invoke this skill in a new conversation that has not seen the answer key or earlier results for the specification.
If the conversation has seen them, that knowledge leaks into the result.

The goal is to find defects in `spec.md`.
Formalize the specification directly in Lean 4 and prove in Lean that each defect exists.
A defect is a contradiction between requirements, a missing condition, a result that is not uniquely determined, a result that changes with how the text is read, or an inconsistency between states and operations.
Implementation proposals and improvements to the wording are out of scope.

## 2. Formalization rules

1. **Keep the constraints of the original text.** Write one Lean proposition per requirement (`def R1 ... : Prop`) and, in the comment just above it, give the requirement ID and a faithful English rendering of its text. Do not weaken or strengthen a requirement.
2. **Do not resolve ambiguities or undefined points on your own.** Handle anything the original text does not decide in one of these two ways.
   - When there is more than one reading, write a separate definition for each reading (for example `R7_readingA`, `R7_readingB`).
   - When a value or a computation is not decided, keep it as an unknown function or value passed as an argument (for example `(g : Nat → Nat)`).
3. **Do not declare `axiom`.** Take unknowns as theorem arguments or as structure fields.
4. **Do not restrict the means of expression.** Use structures, inductive types, functions, lists, inductively defined relations (such as reachability), and universal and existential quantifiers as needed. Times and durations may be represented with `Nat` or similar.
5. **Name and record every assumption.** When you introduce a premise the original text does not state, list it as an assumption and mark the theorems that rely on it as conditional.
6. **Do not translate the specification file.** Formalize from the original text of `spec.md` and leave `spec.md` unchanged. Write every output in English, with no Japanese or other non-English text: all of `Spec.lean`, including the requirement comments of rule 1, and all text in `findings.json`.

## 3. Properties to check

For each relevant group of requirements, try every one of these properties.

| Code | Property | Form of the theorem that shows a defect |
|---|---|---|
| P1 | Global consistency | No behavior satisfies all requirements (`¬ ∃ f, Spec f`) |
| P2 | Conflict at a situation | For some concrete input, no output satisfies all the applicable requirements at once |
| P3 | Missing condition | For some concrete input, no requirement decides the output (two different outputs both satisfy all requirements) |
| P4 | Non-unique result | Requirements apply, yet two different outputs both satisfy all requirements |
| P5 | Reading dependence | Readings A and B give different results for the same input |
| P6 | State and operation | From a state that satisfies the invariant, some operation breaks the invariant, and that state is reachable from the initial state by a sequence of operations |
| P7 | Totality of operations | For some pair of a state and an operation, no requirement defines the result |
| P8 | Stated consequences | A claim the specification says "follows" does not follow from the requirements |

Also record properties you proved to be free of defects, as "no defect" in the list.

## 4. Result status

Give each property and each finding exactly one of these four statuses.

| Status | Meaning |
|---|---|
| `proved` | The theorem is proved without `sorry`. It uses neither an assumption from rule 5 of section 2 nor a choice of reading |
| `conditional` | The theorem is proved without `sorry`, but relies on an assumption or a choice of reading. Write what it relies on in `conditions` |
| `unverified` | The proposition is written but the proof is not finished (`sorry` remains), or the finding was stated only in prose without a Lean proposition |
| `undetermined` | It could not be formalized, or could be neither proved nor refuted. Give the reason |

Every `proved` and `conditional` item must come with a counterexample with concrete values (which input or state, and what happens there).

## 5. How to work

- Work only inside the folder that contains `spec.md` (the working folder below). Do not read any file other than `spec.md` and the files of this skill. Do not search either.
- If the working folder has no `lean-toolchain`, create a `lean-toolchain` containing the single line `leanprover/lean4:v4.36.0`.
- Put all Lean code in one file, `Spec.lean`. Mathlib is not available. Use only the Lean standard library (`omega`, `decide`, `simp`, `grind` and so on are available).
- Check the file by running `lean Spec.lean` in the working folder. At the end it must pass with no errors. `sorry` may remain only in `unverified` items.
- Do not use `native_decide`.
- In `lean_theorem`, write the fully qualified name, including the namespace.
- You do not need to write `#print axioms` after each theorem. The check is done in section 7.

## 6. Output

Save `Spec.lean` and a `findings.json` of the following form in the working folder.

```json
{"document": "spec.md",
 "lean_file": "Spec.lean",
 "assumptions": [{"id": "H1", "statement": "...", "reason": "what the original text does not decide"}],
 "readings": [{"id": "R7_readingA", "description": "...", "requirements": ["R7"]}],
 "checks": [{"property": "P2", "requirements": ["R1", "R3"], "lean_theorem": "...",
             "result": "defect | no_defect | unverified | undetermined",
             "status": "proved | conditional | unverified | undetermined",
             "conditions": [], "note": "..."}],
 "findings": [{"requirements": ["R.."], "property": "P2",
               "counterexample": "the concrete input or state, and what happens there",
               "consequence": "what follows from the requirements, and why it is a problem",
               "lean_theorem": "theorem name (null if not stated as a Lean proposition)",
               "status": "proved | conditional | unverified | undetermined",
               "conditions": ["ids of the assumptions or readings relied on"]}],
 "count": 0}
```

Put only defect findings in `findings`.
Put every property you tried in `checks`, including results with no defect.
If you judge that there is no problem, leave `findings` empty.

## 7. Checking the proofs

After saving `Spec.lean` and `findings.json`, run `check_lean.py` from this skill's folder.

```sh
python3 <this skill's folder>/check_lean.py <working folder>
```

`<working folder>/check/lean-check.json` holds the check result for each theorem claimed as `proved` or `conditional`.
`<working folder>/check/findings-checked.json` is `findings.json` with `effective_status` added. A claim that fails the check gets `effective_status` `unverified`.
Use `effective_status` when reporting results.
