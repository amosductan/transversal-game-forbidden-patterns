# Choosing the missing corner in the transversal game

Directed by Amos Ductan. The proof was developed by OpenAI Codex, with an improvement suggested and reviewed by Claude, and machine-checked in Lean 4. The mathematics is AI-generated and has not had human peer review.

29 December 2026 · [Five-page paper (PDF)](transversal-game.pdf) · [Lean proof](TwoCorners/) · [Reproduction instructions](README.md)

**On a 10 × 10 board, X can lose any 18,121 winning patterns (0.499% of all patterns) and still win by X’s twelfth move.** O can keep every winning pattern. An earlier, simpler argument guarantees 1,409 (0.039%); it is in `Deletion/`. Both are checked in Lean.

The key is to postpone the choice of which corner X leaves open. A forbidden swap can spoil many finishes, but a forbidden three-cycle spoils only one ordered choice of two rows once the diagonal and the rule for playing it are fixed. Counting those choices together for the two corners lets X tolerate many forbidden neighbors.

## Statement

Players alternate claiming one free cell, X first. A player wins immediately on owning all the cells of an allowed permutation, one cell per row and column. An arbitrary list $L$ of permutations is fixed and known before play. X may win on any permutation outside $L$. All cells remain playable. We let O win on any permutation, so the same strategy works when both players are restricted to the same family.

For $n\ge5$ put $N=n-2$ and $D=n\cdot N!$. Choose an integer $1\le j<N-1$ and put

$$
H=\min\{2j(N-j-1),\ 2jN-j(j+1)-(N-1)\},
\qquad K=H+2j\binom n2+2\binom n3.
$$

Both terms defining $H$ are positive. The second starts at $N-1$ and increases over the permitted range.

**Theorem.** If $K|L|<DH$, X can force a win by X’s turn $n+2$.

With a common family, let $g(n)$ be the least size guaranteeing X a win for every family of at least that size. Thus $g(n)\le n!-\lfloor(DH-1)/K\rfloor$. At ten, $j=3$, $H=24$ and $K=534$. The strict test is $534|L|<9{,}676{,}800$, giving $g(10)\le3{,}610{,}679$.

| Side | [Ranđelović, Theorem 6](https://dmtcs.episciences.org/en/articles/19063/download#page=12) | Here with $j=\lfloor n/3\rfloor$ | X wins by turn |
| ---: | ---: | ---: | ---: |
| 5 | Outside stated range | 1 | 7 |
| 6 | 1 | 5 | 8 |
| 7 | 3 | 41 | 9 |
| 8 | 5 | 292 | 10 |
| 9 | 6 | 2,031 | 11 |
| 10 | 8 | 18,121 | 12 |
| 11 | 23 | 173,551 | 13 |
| 12 | 41 | 1,727,999 | 14 |

Both middle columns count arbitrary deletions. The last column applies to the present proof. The simple choice of $j$ need not maximize the finite bound. It gives $H\sim4n^2/9$ and $K\sim2n^3/3$, hence a guarantee of $(2/3+o(1))(n-2)!$ deletions. The fraction is asymptotic to $2/(3n^2)$ and tends to zero. Whether one can guarantee a fixed positive fraction remains open here.

## Proof

### 1. Choose a matching with two safe completions

Measure distance by the number of rows where two permutations disagree. For a permutation $P$, let $A(P)$ and $C(P)$ count members of $L$ at distances two and three respectively. Call $P$ unsafe if $P\in L$ or $2jA(P)+C(P)\ge H$.

Each forbidden permutation contributes to exactly $\binom n2$ swap counts and $2\binom n3$ three-cycle counts. Thus at most $|L|K/H<D$ permutations are unsafe.

X fixes a first row and chooses a column minimizing the number of unsafe permutations agreeing with the move. Fewer than $D/n=N!$ remain. Count all permutations agreeing with X, even those already blocked by O.

After O replies, write $q$ for the side of the square of rows and columns unused by X. It contains at most one O mark, and fewer than $(q-1)!$ unsafe permutations still agree with X. While $q\ge3$, X uses the row of that mark if present, otherwise any unused row. Among at least $q-1$ free columns in the square, X minimizes the remaining count. Different columns count disjoint sets, so fewer than $(q-2)!$ remain. The smaller square is empty before O replies. This proves the invariant. At $q=2$ the count is zero. Both completions on paper are safe.

### 2. Pick a diagonal and a direction

X now owns $N$ disjoint marks. Call their rows and columns **old**. Let $F$ be O’s $N$ marks. At most one lies in the last $2\times2$ square, so at least one diagonal is free. A free diagonal specifies a safe completion $P$. Either corner can be the missing one. Write it as $(b,d)$ with $d=P(b)$. X takes the other corner $(e,f)$ with $f=P(e)$. Let $w$ count marks of $F$ in row $b$ or column $d$.

Call a mark of $F$ a **border mark** if its row or column is still unused by X. Choose the diagonal and the eligible missing corners by these rules.

- If $F$ repeats a row or column, use any free diagonal and consider both directions.
- If $F$ is a matching and has a mark in the last square, that mark meets the row of one free corner and the column of the other. Both directions have $w>0$.
- If $F$ is a matching with no mark in the last square and at least two border marks, choose a diagonal with $w>0$ for both directions. Two hit rows or two hit columns suffice. With one hit row and one hit column, pair them with different corners.
- If $F$ is a matching entirely inside the old square, use either diagonal and consider both directions.
- In the remaining case $F$ is a matching with just one border mark outside the last square and none inside. Use either diagonal and only its direction with $w=1$. Call this the **single case**.

For each eligible direction, try ordered pairs of distinct old rows $r,s$. In the single case also allow row $e$. A candidate row $i$ is live if both $(i,d)$ and $(b,P(i))$ are free. Require both rows live and both permutations obtained by swapping $b$ with $r$ or with $s$ in $P$ allowed.

### 3. Force a choice of finishes

After X takes $(e,f)$, O must block $(b,d)$ or X completes $P$. Use the following plan according to $F$. In each plan require the last cell in the rightmost column (the cross cell) free and the three-cycle it completes allowed.

| Plan | X next | O must block | X then plays | Two winning cells for X |
| --- | --- | --- | --- | --- |
| I, if column $d$ is hit or $w=0$ | $(b,P(r))$ | $(r,d)$ | $(s,d)$ | $(b,P(s))$ or $(r,P(s))$ |
| II, otherwise | $(r,d)$ | $(b,P(r))$ | $(b,P(s))$ | $(s,d)$ or $(s,P(r))$ |

The second block prevents the swap of $b,r$. The first final cell completes the swap of $b,s$. The cross cell completes the reassignment of rows $(b,r,s)$ to columns $(P(r),P(s),d)$ in I or $(P(s),d,P(r))$ in II. Distinctness of the rows and columns keeps these cells separate from both blocks. O can cover only one final cell.

O cannot win on turn $n-1$ with only $n-1$ marks. On turns $n$ and $n+1$ a win requires a matching of size $n-1$ before that move.

- When $w>0$, both prescribed blocks lie on a line already meeting $F$. A matching uses at most one mark on that line and at most $N-1$ elsewhere.
- When $w=0$ and $F$ is not a matching, it contributes at most $N-1$ disjoint marks and the two blocks share a column.
- The remaining $w=0$ case has $F$ a matching entirely in old rows and columns. Plan I uses an old $r$, so O still misses row $e$ and column $f$ after either block. The only possible one-move win would use $(e,f)$, already owned by X.

Thus any deviation from a forced block lets X win immediately, and X finishes by turn $n+2$.

### 4. Count the plans O and the list can spoil

Write $A=A(P)$ and $C=C(P)$. First consider both directions. Let $z$ count marks of $F$ in the old rows and old columns. Of $2N$ old row choices across the two directions, at least $N+z$ are live. A mark in an old row and a remaining column can eliminate that row for only one direction. A mark in a remaining row and an old column likewise eliminates at most one choice. A mark in the last square touches neither kind of test cell for an old row.

Discard each live row whose swap with $b$ is forbidden. These swaps are distinct across both directions since each involves exactly one remaining row. If $g_1,g_2$ choices survive, then $g_1+g_2\ge N+z-A$. Each old internal mark can block one cross per direction at most. Each other ordered pair needs a different three-cycle to defeat it. Indeed, the only remaining row in the support identifies $b$, the plan is fixed for that direction, and the cycle then identifies the order of $r,s$.

If every plan failed, $C\ge g_1(g_1-1)+g_2(g_2-1)-2z$. For any integer $g$, $(g-j)(g-j-1)\ge0$ gives $g(g-1)\ge2jg-j(j+1)$. Hence

$$
2jA+C\ge 2j(N-j-1)+(2j-2)z\ge H.
$$

In the single case, row $e$ is live because the last square had no O mark. Of $N+1$ candidates at most one is lost to the line hit, leaving at least $g\ge N-A$ after removing forbidden swaps. The one mark on that line cannot block a cross. Each of the other $N-1$ marks blocks at most one. Again the ordered pairs have distinct cycles within the chosen direction. Failure would give

$$
2jA+C\ge 2jA+g(g-1)-(N-1)\ge2jN-j(j+1)-(N-1)\ge H.
$$

Both conclusions contradict safety. X can select a successful direction and pair **before** playing the first corner. This proves the theorem.

## Credit and scope

The opening rule and the two threat sequences come from [Guan, §§4–5](https://arxiv.org/pdf/2608.13501#page=7). [Ranđelović, §3](https://dmtcs.episciences.org/en/articles/19063/download#page=12) introduced the family threshold and uses choices across a row. The argument here weights forbidden swaps separately from forbidden cycles and counts both choices of the missing corner. It was found by AI systems working at my direction: OpenAI Codex wrote the proof, after Anthropic's Claude suggested exploiting the missing row and the alternative pairs in Guan’s finish.

The strategy may need factorially many counts. The estimate is a sufficient condition, with no claim that it is sharp. Earlier work and the checks are listed in `README.md`.
