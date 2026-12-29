# A fast win in the transversal game with forbidden patterns

X still wins, and by the same deadline, after many winning patterns are deleted.

Directed by Amos Ductan. The proof was developed by OpenAI Codex, with an improvement suggested and reviewed by Claude, and machine-checked in Lean 4. The mathematics is AI-generated and has not had human peer review.

[Read the five-page paper (PDF)](transversal-game.pdf) · [Read the proof online](PROOF.md) · 29 December 2026

**Checking continues.** Both theorems below compile in Lean 4 and pass kernel replay. A separate AI review compared the formal statements with the rules of the game. Please [open an issue](https://github.com/amosductan/transversal-game-forbidden-patterns/issues) if you find an error or earlier work.

The Lean files, programs and outputs are available under the [MIT license](LICENSE). The text, including the paper, is available under [CC BY 4.0](LICENSE-TEXT.md).

## Question
Two players, X first, take turns claiming empty cells of an n x n board. A player wins on owning all n cells of a transversal: one
cell in each row and each column, that is, a permutation. [Guan](https://arxiv.org/abs/2608.13501) showed X can force a win by X's
turn n + 2.

In the family version ([Ranđelović](https://dmtcs.episciences.org/en/articles/19063), section 3), some permutations are struck from the
list of winning patterns before play; every cell stays playable. Let g(n) be the least size such that every family of at least that
many allowed patterns still lets X force a win. His Theorem 6 bounds g(n) from above. On a 10 x 10 board it allows 8 arbitrary
deletions out of 10! = 3,628,800.

How many arbitrary deletions can X survive?

## Result
Let n >= 5, N = n - 2 and D = n * N!. For an integer j with 1 <= j < N - 1 put

    H = min( 2j(N - j - 1),  2jN - j(j + 1) - (N - 1) )
    K = H + 2j * C(n,2) + 2 * C(n,3)

**Theorem (two corners).** Fix any list L of permutations, known to both players before play. If K * |L| < D * H, then X can force
a win on a permutation outside L by X's turn n + 2, even if O may still win on every permutation.

So g(n) <= n! - floor((D * H - 1) / K).

**Theorem (earlier, simpler).** For n >= 4, the same conclusion holds whenever |L| * (1 + C(n,2) + 2 C(n,3)) < n * (n - 2)!.

| n | Theorem 6 (Ranđelović) | Simpler theorem | Two corners, j = floor(n/3) | Share of n! | X wins by turn |
|---:|---:|---:|---:|---:|---:|
| 5 | outside its range | 0 | 1 | 0.83% | 7 |
| 6 | 1 | 2 | 5 | 0.69% | 8 |
| 7 | 3 | 9 | 41 | 0.81% | 9 |
| 8 | 5 | 40 | 292 | 0.72% | 10 |
| 9 | 6 | 221 | 2,031 | 0.56% | 11 |
| 10 | 8 | 1,409 | 18,121 | 0.50% | 12 |
| 11 | 23 | 10,341 | 173,551 | 0.43% | 13 |
| 12 | 41 | 85,888 | 1,727,999 | 0.36% | 14 |

Each count is the number of arbitrary deletions after which X is still guaranteed to win. At n = 10: g(10) <= 3,610,679, where
Theorem 6 gives 3,628,792. The Theorem 6 column is our evaluation of his formula.

## Limits
- **The guaranteed share shrinks to zero**, roughly 2/(3n^2). Whether X can survive a fixed positive fraction of deletions is open.
  From the other side, [DannyExperiments](https://doi.org/10.5281/zenodo.24572927) gives families of density about 39% on which O can
  stop X, so the two bounds are far apart.
- These are sufficient conditions. Nothing here says 18,122 deletions can defeat X.
- The deletion list must be fixed before play.
- The 2/(3n^2) rate is a hand calculation; the Lean statements are the finite inequalities for every n.
- X's strategy is explicit but counts permutations, so it is not efficient.
- Not reviewed by a human mathematician. Lean checks the proofs, not whether the definitions say what is intended; read `Deletion/Play.lean`
  (`Owns`, `Force`) and the theorem statements at the end of `TwoCorners/Victory.lean` for that.

## What is in Lean
Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, on top of Guan's Lean development at revision
`ac539582f5a07056076ae4138ed5c093c5b5cd07`. Axioms used: `propext`, `Classical.choice`, `Quot.sound` only.

| Statement | Where |
|---|---|
| Two corners, O unrestricted | `Corners.unrestrictedO` in `TwoCorners/Victory.lean` |
| Two corners, any deletion list for O as well | `Corners.weighted` |
| g(n) <= n! - floor((DH - 1)/K) | `Corners.gEstimate` (`g` is defined just above it) |
| 18,121 deletions at n = 10, win by turn 12 | `Corners.ten`, `Corners.tenShared` |
| g(10) <= 3,610,679 | `Corners.tenFamilies` |
| Simpler theorem | `Deletion.arbitraryDeletions` in `Deletion/Result.lean` |
| 1,409 deletions at n = 10 | `Deletion.ten` |
| 2,176 deletions clustered around one permutation, n = 10 | `Deletion.tenCluster` in `Deletion/Cluster.lean` |
| `Force` with no deletions is Guan's `XCanWin` | `Deletion.unrestricted` in `Deletion/Play.lean` |

`PROOF.md` is the hand proof of the two-corner theorem.

## Checks
- **Lean kernel.** `TwoCorners/build.txt` and `Deletion/build.txt` are the recorded builds. Before posting, the two-corner build was
  repeated from a fresh copy of this repository with Guan's files downloaded anew: same assembled-proof hash (`b34f58f6...`), all 17
  axiom reports clean, kernel replay complete.
- **Statement review.** A separate Claude session, given only the definitions and theorem statements, checked that they describe the
  game above (draws, the last free cell, O's unrestricted wins, the definition of g) and the n = 10 arithmetic. It did not compile anything.
- **Small boards, by exhaustion** (`checks/`). `six.py` plays the strategy on the 6 x 6 board against every O reply for every pair of
  deletions (258,840 pairs in 10 classes, 10,383,450 opening histories). `audit.py` checks the endgame counting inequality for every
  O position on boards of side 5, 6 and 7. These test the strategy; they are not the proof.
- **Fresh reviewer passes** by further AI sessions on the hand proof and on the Lean build found nothing to fix.

## Earlier work
- **The game, the n + 2 strategy and its Lean proof** are Kevin Guan's ([paper](https://arxiv.org/abs/2608.13501),
  [repository](https://github.com/keverage-guan/transversal)). The opening rule and both finishing sequences used here are his.
- **The family threshold g(n) and Theorem 6** are Žarko Ranđelović's, as is the idea of using the free choice of column across a row.
- **That n + 2 is optimal** (Guan's Conjecture 14) was shown publicly before this work by
  [Octopus](https://github.com/octopus-sios/math-killer/blob/233045cb629add2bd26429d142f1ae41c983bf61/results/guan-transversal-achievement/PROOF.md),
  [Zihong Wei](https://github.com/baimo923127-ops/ai-assisted-conjectures/tree/046105964ed380ad547a436bda6850724258f613/transversal-game) and
  [sparklesviii23](https://github.com/sparklesviii23/solved-conjectures/tree/fc601f62b8acce31491f78bfd6961c7ea4e0cc13/results/game-theory/guan-2026-conjecture-14).
  Nothing here claims that result.
- **Lower bounds on g(n)**: the pairing families of [DannyExperiments](https://doi.org/10.5281/zenodo.24572927).
- I found no earlier public bound on g(n) that beats Theorem 6, in searches of Zenodo, DataCite, GitHub, arXiv and OpenAlex on 28 and 29
  December 2026. Two Zenodo records by Zixuan He on this game
  had been removed by Zenodo and could not be read; their abstracts concern the game's length and small families. Google Scholar and
  a few aggregator repositories could not be searched.

## Reproduce
64-bit Windows (the memory cap uses Windows Job Objects), Python 3.11+, Git, Lean 4.36.0, and a Lake `packages` folder holding Mathlib
built at the revision above.
```
python -B Deletion/verify.py <packages> --fetch --replay    # downloads Guan's ten files, checks their hashes; simpler theorem
python -B TwoCorners/verify.py --packages <packages> --replay   # two-corner theorem; about 10 minutes, under 4 GiB
python -B checks/six.py
python -B checks/audit.py
```
Add `--bin <folder with lean.exe>` if Lean isn't at the default elan path. Guan's files aren't redistributed here.
