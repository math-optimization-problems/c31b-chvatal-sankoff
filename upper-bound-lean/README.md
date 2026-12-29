# Four-Letter Chvatal-Sankoff Constant (`C_31b`) — Upper Bound Package

Lean 4.36.0 + Mathlib v4.36.0 proof of `Chvatal31b.upper_bound`:

$$\lim_{n \to \infty} \frac{\mathbb{E}[L_n]}{n} = C_{31b} \le \frac{20}{29}.$$

- `Challenge.lean`: standalone statement (zero local imports, one Comparator placeholder `sorry`).
- `Solution.lean`: proves `Chvatal31b.upper_bound` with zero `sorry`.
- `Chvatal31b/Defs.lean`: `lcsLen`, `expectedLcs4`, and `c31b`.
- `Chvatal31b/LcsFekete.lean`: superadditivity and Fekete convergence of `expectedLcs4 n / n` to `c31b`.
- `Chvatal31b/AutomatonCore.lean`, `StateTables.lean`, `EdgeTables.lean`, `CW*.lean`: zero-Mathlib 4,640-state automaton tables and kernel-checked integer Collatz-Wielandt inequalities.
- `Chvatal31b/Equivariance.lean`, `Covering.lean`, `Endgame.lean`: $S_4$ equivariance, injective canonical-backtrack covering, suffix restoration, and AM-GM / integer-power endgame.

## Build

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

## License

MIT. Copyright (c) 2026 G. Du.
