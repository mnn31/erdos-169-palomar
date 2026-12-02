# Erdős Problem 169: f(k) > (2/3) log W(k)

For [Erdős Problem 169](https://www.erdosproblems.com/169): let `f(k)` be the supremum of
`∑ 1/n` over sets of positive integers with no `k`-term arithmetic progression, and `W(k)` the
two-colour van der Waerden number. This project proves in Lean 4 with Mathlib that
`f(k) > (2/3) log W(k)` for every `k ≥ 3`, improving the constant `1/2` that Erdős and Graham asked
to beat.

`Challenge.lean` has the statements, `Solution.lean` the proofs. Definitions and statements follow
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

Proofs and Lean formalization assisted with Claude (Anthropic).

```bash
lake exe cache get
lake build
```

Apache 2.0, see `LICENSE`.
