# Credits and acknowledgements

## Authorship and AI disclosure

**Damian Reda** ([@damred](https://github.com/damred)) initiated the project, selected the problem, directed the research, identified relevant developments, challenged intermediate results and oversaw the project through completion.

The proof was AI-generated under human direction. OpenAI’s ChatGPT and Codex carried out much of the mathematical research, developed the argument, wrote and debugged the Lean formalization, and ran the verification checks. This work included extending the construction to every sufficiently large exponent.

Codex adapted the [original proof](https://github.com/damred/erdos-470-ii/tree/1412fa1acc0e29f56ecf7f69246d05976f561bd3) to Lean 4.37.0 and reviewed statement alignment and attribution. This review involved the same AI system used in development. [VERIFICATION.md](VERIFICATION.md) distinguishes successful compilation from independent replay.

Anthropic’s Claude traced the memory exhaustion in an earlier replay to dependency lemmas, selected the current dependency revisions, ran the replays of the complete proof and updated the verification record. Claude also wrote [the Challenge](Erdos470Paper1Challenge.lean) and [the Answer](Erdos470Paper1Answer.lean) for Paper I. They restate results of the development and derive them from it.

The results of Paper I on pair counts, counting by size, concentration and consecutive gaps were developed in the same way, with ChatGPT and Codex under the direction of Damian Reda. No independent human review of the proofs is claimed.

## Mathematical contributions and prior work

- **S. J. Benkoski and Paul Erdős** posed the question of [infinitely many primitive weird numbers](https://www.erdosproblems.com/470) in *On weird and pseudoperfect numbers*, Mathematics of Computation 28 (1974), 617–623.
- **Giuseppe Melfi** gave a sufficient condition for $2^kpq$ to be primitive weird (Theorem 1) and conjectured that infinitely many such numbers exist (Conjecture 1) and that relative gaps between consecutive primitive weird numbers have lower limit zero (Conjecture 2) in [*On the conditional infiniteness of primitive weird numbers*](https://doi.org/10.1016/j.jnt.2014.07.024), Journal of Number Theory 147 (2015), 508–514. Melfi also cites earlier work on this family by **S. Kravitz** and **S. Pajunen**.
- **G. Amato, M. F. Hasler, G. Melfi and M. Parton** wrote [*Primitive weird numbers having more than three distinct prime factors*](https://arxiv.org/abs/1803.00324), part of the mathematical background for the divisor argument.
- **[grp06](https://github.com/grp06/erdos-470/tree/186acdfd54c868f4c3cbc95bb17a0c064a7e538f)** proposed an earlier proof of Erdős 470(ii). The use of quadratic phases on a product grid directly inspired [Erdos470Modes.lean](Erdos470Modes.lean). See [MELFI.md](MELFI.md) for a detailed comparison.

- **D. E. Iannucci** studied the family in [*On primitive weird numbers of the form $2^kpq$*](https://arxiv.org/abs/1504.02761) (2015).
- **grp06** also proposed a lower bound of order $2^k/k$ for the number of pairs and, in [a companion manuscript](https://github.com/grp06/erdos-470/blob/186acdfd54c868f4c3cbc95bb17a0c064a7e538f/prime-ratios/ratios.tex), the two-sided order of the count by size.
- **[Hiphex](https://github.com/Hiphex/erdos-470-ii/tree/82722df078a8a227656e284a020020550d4c6db6)** gave an independent elementary proof of the lower bounds for the pair count and the count by size, with a Lean formalization, on 26 December 2026. Its [cluster theorem](https://github.com/Hiphex/erdos-470-ii/tree/82722df078a8a227656e284a020020550d4c6db6/clusters) also covers the lower bound above the exponent $7/9$. That code is not used here.
- **G. Amato, M. F. Hasler, G. Melfi and M. Parton** proved, assuming the Riemann hypothesis, that primitive weird numbers with any prescribed number $r\ge3$ of distinct prime factors exist. Their [Lean formalization](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000296&version=1) is independent of this one.

## Formalization dependencies

- **Levent Alpöge and Claude** for the underlying proof of Dirichlet GRH, and the contributors to [the community edition](https://github.com/leanprover-community/riemann-hypothesis/tree/fc3e15e862ebc60efb51bf7827ec665ae5605edf) for the module-based development used here. The original Lean 4.35.0 proof used [the compact edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact).
- **Vlado Vojdanovski and contributors** for the formalized twisted prime-sum estimates in [ordinary-chowla](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d/Chowla/PrimeTwist).
- **Rahil Banthia** for [grh-bridge-lean](https://github.com/anotb/grh-bridge-lean), whose analytic lemmas the ordinary-chowla project adapted in [ErdosGRH](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d/ErdosGRH).
- **[Left to Solve](https://lefttosolve.com)** and its contributors, particularly @hyprspacecoyote, @ivillar and @biondadave, for earlier reductions and divisor arguments.
- **[Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/470.lean)** for the formal problem statement.
- The **Lean and Mathlib communities** for the proof assistant and mathematical library.

The 24 files under `Chowla/PrimeTwist` and `ErdosGRH/Bridge` are unchanged copies from [ordinary-chowla](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d). [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) records their original Git identifiers. The [Chowla license](Chowla/LICENSE), [bridge license](ErdosGRH/LICENSE), [upstream GRH license](ErdosGRH/LICENSE-grh-lean), [bridge notice](ErdosGRH/NOTICE) and [citation](ErdosGRH/CITATION.cff) accompany them.

[REFERENCES.bib](REFERENCES.bib) collects the mathematical and software references. Additional attribution appears in the source headers and [NOTICE.txt](NOTICE.txt).
