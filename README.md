# Parity of constant terms of reciprocal divisor-sum series

**Daniel Cahill** · [Preprint](https://hexagonmath.org/2612.12672v1) · [Statement](Challenge.lean) · [Proof](Solution.lean)

The parity of the constant coefficient of a reciprocal power of a divisor-sum series satisfies both clauses of Barry Brent’s Conjecture 8.

## What the proof covers

For every positive exponent n the constant term for divisor counts is odd exactly when 3 divides n. For sums of divisors it is always odd. Both statements concern integral Laurent series.

- `ZNEW06.Brent_Conjecture8` — Conjecture 8, both assertions
- `ZNEW06.reciprocal_unique` — Uniqueness of the Laurent reciprocal
- `ZNEW06.reciprocal_is_inverse` — Inverse identity

## Proof outline

The proof constructs the Laurent inverse using a normalized unit, reduces the coefficient calculation modulo two and uses derivative identities and recurrences for odd and even exponents.

## Sources and earlier work

- [On the constant terms of certain Laurent series](https://doi.org/10.20944/preprints202306.1164.v6). Barry Brent formulated Conjecture 8 in Section 7.
- [Brent’s experimental notebooks](https://github.com/barry314159a/NewmanShanks/tree/main/conjectures%26remarks/conjecture%208). Brent supplied the earlier numerical computations.
- [Earlier Lean work](https://hexagonmath.org/src/2612.12672v1). The Lean 4.19.0 source was combined into one public module and ported to Lean 4.37.1. The port updates coefficient, derivative, residue and induction APIs.

## Reproduction

Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The theorem statements in `Challenge.lean` use deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

The preprint describes AI assistance with the mathematics, formalization and writing under human direction. It does not specify the original model version. OpenAI Codex (GPT-6) packaged the proof for Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.
