# Upper Bound on the Four-Letter Chvatal-Sankoff Constant ($C_{31b}$)

Lean 4.36.0 + Mathlib v4.36.0 formalization proving Fekete convergence of $\mathbb{E}[L_n] / n$ to $C_{31b}$ and

$$C_{31b} \le \frac{20}{29} \approx 0.689655$$

for the expected longest common subsequence length of two independent uniformly random words over a four-letter alphabet (`teorth/optimizationproblems` constant `31b`).

This improves upon the current unstarred (independently verified / machine-checked) bound $83/120 \approx 0.691667$ in `teorth/optimizationproblems` (`[Hou2026-31b]`, `PALOMAR-2026-12-23-000079`) by $0.002011$. The same table also records tighter unrefereed computer-assisted ("starred") upper bounds not formalized in Lean, including `0.678862*` (`[Kir2026]`), `0.676635618136*` (`[Son2026-kary-repeats]`, using lag-1/lag-2 repetition weights and selective $X$-lowering), and `0.67640970278747*` (`[Son2026-kary-lag3]`).

## Method

- **Fekete convergence (`Chvatal31b/LcsFekete.lean`)**: Establishes superadditivity and boundedness of $n \mapsto \mathbb{E}[L_n]$ over `Fin 4`, proving convergence of $\mathbb{E}[L_n] / n$ to $C_{31b} = \sup_{n \ge 1} \mathbb{E}[L_n] / n$.
- **Canonical 4,640-state automaton with repetition weights (`Chvatal31b/AutomatonCore.lean`, `StateTables.lean`, `EdgeTables.lean`, `Equivariance.lean`)**: Constructs a 4,640-state automaton on LCS-DP frontier states, quotiented by the $S_4$ action on the four-letter alphabet; transitions carry weights $z \cdot a^{\ell_1} b^{\ell_2}$ with $z = 13/100$, $a = 116/100$, and $b = 106/100$ weighting lag-1 and lag-2 letter repetitions.
- **Exact-integer Collatz–Wielandt certificate and AM-GM endgame (`Chvatal31b/CW*.lean`, `Endgame.lean`, `Covering.lean`)**: Verifies the spectral inequality at $\lambda = 1743422 / 10^7$ across all 4,640 states by integer arithmetic inside Lean's kernel, shows each word pair maps injectively to an automaton path plus two suffixes, and closes $C_{31b} \le 20/29$ via finite weighted AM-GM and an exact integer power check.

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for the module overview and theorem isolation details.

## References

- `[L2009]` G. S. Lueker, *Improved bounds on the average length of longest common subsequences*, *J. ACM* **56** (2009), no. 3. `doi:10.1145/1516512.1516519`
- `[KS2009]` M. Kiwi and J. Soto, *On a speculated relation between Chvátal–Sankoff constants of several sequences*, *Combin. Probab. Comput.* **18** (2009). `doi:10.1017/s0963548309009900`
- `[Hou2026-31b]` A. Houlberg, Lean 4 formalization of $C_{31b} \le 83/120$ (`PALOMAR-2026-12-23-000079`). <https://github.com/joangorting/ainders-chvatal-sankoff-31b-palomar>
- `[Kir2026]` W. Kirschenman, *A rigorous upper bound for the four-letter Chvátal–Sankoff constant ($C_{31b} \le 0.678862$)* (2026, unrefereed). <https://github.com/willk30/optimization-certificates/tree/ab5bedb47f8814abfc041291aa6f8dc27ed3b259/c31b-upper>
- `[Son2026-kary-repeats]` Sonny, *Direct single-step mask-closed automaton with lag-1/lag-2 repetition weights ($C_{31b} < 0.676635618136$)* (2026, unrefereed). <https://github.com/SonnyChecksIn/chvatal-sankoff-31b-kary-repeats/tree/cdc66cca2e56a1150491a7b099f89ea90c5d1c25>
- `[Son2026-kary-lag3]` Sonny, *Direct single-step mask-closed automaton with lag-1/2/3 repetition weights ($C_{31b} < 0.67640970278747$)* (2026, unrefereed). <https://github.com/SonnyChecksIn/chvatal-sankoff-31b-lag3/tree/9218f60989312b68531ef88510e0c01930837dd4>

## Build

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

## License

MIT. Copyright (c) 2026 G. Du.
