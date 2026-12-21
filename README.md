# A skew-symmetric quaternary conference matrix of order 98

A Lean 4 (Mathlib) proof that a skew-symmetric quaternary conference matrix of order 98 exists. The construction starts with four sign matrices indexed by the 49 points of the plane over the field with seven elements.

Dragomir Ž. Đoković, Ilias S. Kotsireas, Kishan Kumar, Pádraig Ó Catháin, and Jennifer Seberry list 98 as the smallest open order for skew-symmetric quaternary conference matrices in their table of construction ingredients. [*Skew and symmetric Hadamard matrices*, arXiv:2612.12658, posted 2026-12-08](https://arxiv.org/abs/2612.12658)

**Statement.** `F12658i13.op_R1` in `Challenge.lean` states that a complex matrix $U$ indexed by `Fin 98` exists with $U_{aa}=0$ for every $a$, $U_{ab}\in\{1,-1,i,-i\}$ for every $a\ne b$, $U^{\mathsf T}=-U$, and $UU^*=97I_{98}$, where $U^*$ is the conjugate transpose. `Solution.lean` proves this existence statement using `F12658i13.aux_op_R1` from `Final.lean`.

**Proof.**

1. **The four sign matrices.** On $G=\mathbb F_7^2$, use the directions $v_j=(1,j)$ for $0\le j\le6$ and $v_7=(0,1)$. The origin gets the four values $(1,1,1,-1)$. A nonzero point $(x,y)$ has the form $tv_7$ with $t=y$ if $x=0$, and $tv_j$ with $t=x$, $j=y/x$ if $x\ne0$. The four values on $tv_j$ are $a_j\chi(t)$, $b_j\chi(t)$, $c_j+\gamma_j\chi(t)$, and $d_j+\delta_j\chi(t)$, using the eight rows encoded by `lineConstant7` and `lineChiCoefficient7`. Here $\chi(0)=0$, $\chi=1$ on $\{1,2,4\}$, and $\chi=-1$ on $\{3,5,6\}$. The coefficients $a_j,b_j$ are signs, and each of the pairs $(c_j,\gamma_j)$ and $(d_j,\delta_j)$ has one zero and one sign. Negation swaps the two nonzero character classes, so the first two functions are odd away from the origin. For each function $f_X$, set $X_{x,y}=f_X(y-x)$. On the diagonal the first two matrices have entry 1, and away from it their transposed entries are negatives. Thus $A+A^{\mathsf T}=B+B^{\mathsf T}=2I_{49}$. `N_A1` checks the unique direction and character properties by finite cases. `N_A2` checks all four sign tables at all points and the skew identities for the $A$ and $B$ tables.

2. **The sum of the four Gram matrices.** In the natural-language proof, the 49 additive characters $w_\ell(x)=\zeta^{\ell(x)}$, with $\zeta=e^{2\pi i/7}$ and $\ell:G\to\mathbb F_7$ linear, form an orthogonal basis. For distinct forms their difference takes each value seven times, so the inner product is zero. On $w_\ell$, the eigenvalue of $X$ is $\sum_g f_X(g)\zeta^{\ell(g)}$, and that of $X^{\mathsf T}$ is its conjugate. For $\ell=0$ the four eigenvalues are $1,1,13,5$, with squared magnitudes summing to 196. For $\ell\ne0$ write $\ell=k\ell_j$ with $k\ne0$, where $\ell_j(x,y)=y-jx$ for $j<7$ and $\ell_7(x,y)=x$. On direction $v_r$, the unweighted sum over $t\ne0$ is 6 for $r=j$ and $-1$ otherwise. The character-weighted sum is zero for $r=j$. For $r\ne j$, substituting $t\ell(v_r)$ gives $\chi(k)\chi(\ell_j(v_r))s$, where $s=b-\bar b$ and $b=\zeta+\zeta^2+\zeta^4$. This uses multiplicativity of $\chi$ on nonzero residues, since $\{1,2,4\}$ is an index-two subgroup. The six ordered differences of distinct elements of $\{1,2,4\}$ run through all nonzero residues, giving $b\bar b=2$. Since $b+\bar b=-1$, the purely imaginary $s$ has $|s|^2=7$.

   Multiplying the four character-coefficient columns by the row $\bigl(\chi(\ell_j(v_r))\bigr)_r$ gives the integer multipliers $(a'_j,b'_j,c'_j,d'_j)$ of $\chi(k)s$. For $j,r<7$ the row entry is $\chi(r-j)$. It is 1 when exactly one of $j,r$ is 7 and 0 when both are 7. The real parts are $1,1,p_j,q_j$, with $p_j=-1+7c_j$ and $q_j=-2+7d_j$ from the unweighted sums. Each row gives the same total for either sign of $\chi(k)$.

   | $j$ | $(a'_j,b'_j,c'_j,d'_j)$ | $(p_j,q_j)$ | Sum of squared magnitudes |
   | --- | --- | --- | --- |
   | 0 | $(-1,-3,0,3)$ | $(6,5)$ | $2+61+7\cdot19=196$ |
   | 1 | $(-3,-1,0,-3)$ | $(6,5)$ | $2+61+7\cdot19=196$ |
   | 2 | $(3,-3,0,1)$ | $(6,5)$ | $2+61+7\cdot19=196$ |
   | 3 | $(-3,-3,-2,0)$ | $(6,-2)$ | $2+40+7\cdot22=196$ |
   | 4 | $(1,5,-1,0)$ | $(-1,-2)$ | $2+5+7\cdot27=196$ |
   | 5 | $(-5,-1,1,0)$ | $(-1,-2)$ | $2+5+7\cdot27=196$ |
   | 6 | $(1,-1,2,-1)$ | $(-8,-9)$ | $2+145+7\cdot7=196$ |
   | 7 | $(1,-1,-2,-1)$ | $(-8,-9)$ | $2+145+7\cdot7=196$ |

   Lean proves the same identity by integer autocorrelation. In `N_A3`, shifting the summation index by $-x$ identifies the $(x,y)$ entry of $XX^{\mathsf T}$ with $\sum_{t\in G}f_X(t)f_X(t-d)$ for $d=y-x$. `total_correlation7` in `N_A4` uses `decide +kernel` to check the sum of the four integer autocorrelations over all 49 displacements. It is 196 at $d=0$ and 0 at every nonzero $d$. `realKernel7_properties` in `N_A5` casts the calculation to the reals and combines it with the sign and skew conditions, giving $AA^{\mathsf T}+BB^{\mathsf T}+CC^{\mathsf T}+DD^{\mathsf T}=196I_{49}$.

3. **The real block construction.** The block calculation works over a finite abelian group $G$ of size $m$ with four real sign kernels, the two skew identities above, and Gram sum $4mI_m$. The kernels and their transposes commute by reindexing the product sum via $t\mapsto x+y-t$ (`N_B1`). For the reversal permutation $R$ induced by $x\mapsto-x$, $R^{\mathsf T}=R$, $R^2=I_m$, $RXR=X^{\mathsf T}$, and $XR$ is symmetric (`N_B2`). With $E=A-I_m$, the four rows of blocks of $S$ are

   $$
   \begin{pmatrix}
   E & BR & CR & DR \\
   -BR & E & -D^{\mathsf T}R & C^{\mathsf T}R \\
   -CR & D^{\mathsf T}R & E & -B^{\mathsf T}R \\
   -DR & -C^{\mathsf T}R & B^{\mathsf T}R & E
   \end{pmatrix}.
   $$

   For $H=S+I_{4m}$, the four diagonal blocks give $A+A^{\mathsf T}=2I_m$ in $H+H^{\mathsf T}$, while the opposite off-diagonal blocks cancel because $XR$ is symmetric, including when $X$ is a transposed kernel. Reversal permutes entries and changing signs preserves the sign set. `N_B3` obtains zero diagonal, signs off the diagonal, and $S^{\mathsf T}=-S$.

   For $HH^{\mathsf T}$, `N_B4` expands all four diagonal blocks. Row 1 gives $AA^{\mathsf T}+BB^{\mathsf T}+CC^{\mathsf T}+DD^{\mathsf T}$. Row 2 gives $BB^{\mathsf T}+AA^{\mathsf T}+D^{\mathsf T}D+C^{\mathsf T}C$. Row 3 gives $CC^{\mathsf T}+D^{\mathsf T}D+AA^{\mathsf T}+B^{\mathsf T}B$. Row 4 gives $DD^{\mathsf T}+C^{\mathsf T}C+B^{\mathsf T}B+AA^{\mathsf T}$. Each is the same sum since every kernel commutes with its transpose. `N_B5` expands the six upper blocks. Writing $[X,Y]=XY-YX$, the expressions after simplifying reversal are

   | Block (one-based) | Expression |
   | --- | --- |
   | $(1,2)$ | $[B,A]R+[D,C]$ |
   | $(1,3)$ | $[C,A]R+[B,D]$ |
   | $(1,4)$ | $[D,A]R+[C,B]$ |
   | $(2,3)$ | $[B,C^{\mathsf T}]+[A,D^{\mathsf T}]R$ |
   | $(2,4)$ | $[B,D^{\mathsf T}]+[C^{\mathsf T},A]R$ |
   | $(3,4)$ | $[C,D^{\mathsf T}]+[A,B^{\mathsf T}]R$ |

   All six vanish by commutativity, and the lower blocks vanish by symmetry of $HH^{\mathsf T}$. `N_B6` combines the diagonal, upper, and lower cases and uses $HH^{\mathsf T}=I_{4m}-S^2$ to get $S^2=(1-4m)I_{4m}$.

4. **The pairing identity and basis.** Put $J_1=\left(\begin{smallmatrix}0&R\\-R&0\end{smallmatrix}\right)$ and $J=\operatorname{diag}(J_1,-J_1)$. `construction_anticommute` in `N_B7` expands $SJ+JS$ in all 16 block positions. In the first pair of block rows, its diagonal terms are $-B-B^{\mathsf T}$, and in the second they are $-B^{\mathsf T}-B$. Both equal $-2I_m$. Within each pair the off-diagonal terms are signed copies of $ER+RE=0$, which follows from $RA=A^{\mathsf T}R$ and $A+A^{\mathsf T}=2I_m$. Across the two pairs, the upper block $M=\left(\begin{smallmatrix}CR&DR\\-D^{\mathsf T}R&C^{\mathsf T}R\end{smallmatrix}\right)$ satisfies $J_1M=MJ_1=\left(\begin{smallmatrix}-D&C\\-C^{\mathsf T}&-D^{\mathsf T}\end{smallmatrix}\right)$, so the upper contribution $J_1M-MJ_1$ is zero. The lower contribution is its transpose since $S$ and $J$ are skew-symmetric. Thus $SJ+JS=-2I_{4m}$.

   For $m=49$, pair the basis vectors as $(e_{1,x},e_{2,-x})$ and $(e_{3,x},-e_{4,-x})$, using all 49 points in each group. Negation permutes the points, so every basis vector is used once up to sign. In each kind of pair, $J$ sends the first basis vector to the negative of the second and sends the second to the first. There are no entries between distinct pairs. `N_C2` verifies these cases on the two group labels and the two positions within each pair, yielding $K=I_{98}\otimes J_0$ with $J_0=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. In `N_C1`, the two signs at each intermediate index square to 1 in the product sum. Diagonal entries of a scalar identity retain their value, and off-diagonal entries stay zero by injectivity of the reindexing. The same signed reindexing preserves addition, zero diagonal, off-diagonal signs, and skew-symmetry. `N_C3` transports both identities to the new matrix $S_0$, giving $S_0^2=-195I_{196}$ and $S_0K+KS_0=-2I_{196}$.

5. **Decoding the complex matrix.** `N_D1` checks $K^{\mathsf T}=-K$ and $K^2=-I_{196}$. For $T=S_0-K$, expansion gives $TK+KT=(S_0K+KS_0)-2K^2=0$ and $T^2=S_0^2-(S_0K+KS_0)+K^2=-194I_{196}$. `N_D2` reads the first row of the anticommutation identity in each $2\times2$ block. For a block with rows $(p,q)$ and $(r,s)$, the two equations are $r-q=0$ and $p+s=0$. Hence each block is symmetric with rows $(p,q)$ and $(q,-p)$. Since $T$ itself is skew-symmetric, swapping the two block labels negates both $p$ and $q$. In particular they vanish on diagonal blocks. Set $P_{ab}=(p_{ab}+q_{ab})/2$ and $Q_{ab}=(p_{ab}-q_{ab})/2$. `N_D3` proves both parts skew-symmetric, which gives zero diagonal and $U^{\mathsf T}=-U$ for $U=P+iQ$. For distinct block labels, $K$ is zero there and $p,q$ are signs from $S_0$. The cases $(1,1),(-1,-1),(1,-1),(-1,1)$ give $1,-1,i,-i$, respectively.

   `N_D4` writes $T=P\otimes L+Q\otimes N$, with $L=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$ and $N=\left(\begin{smallmatrix}1&-1\\-1&-1\end{smallmatrix}\right)$. Direct multiplication gives $L^2=N^2=2I_2$ and $LN=-NL=\left(\begin{smallmatrix}0&-2\\2&0\end{smallmatrix}\right)$. `N_D5` expands the square as $2(P^2+Q^2)\otimes I_2+(PQ-QP)\otimes LN$. Comparing the top-left entry within each block with $T^2$ gives $P^2+Q^2=-97I_{98}$, with value $-97$ for equal block labels and zero for distinct ones. Comparing the top-right entry gives $-2(PQ-QP)_{ab}=0$ in both cases. In `N_D6`, skewness gives $U^*=-P+iQ$. The real part of $UU^*$ is $-P^2-Q^2$, giving 97 on the diagonal and zero off it. The imaginary part is $PQ-QP$, giving zero on and off the diagonal. `Final.lean` instantiates these steps with $|G|=49$ and 98 pairs, supplies positivity of 98 for the natural-number scalar in `complex_parts_gram`, and returns `decodeComplex T` as the witness.

**Status and honesty notes.**

- LLM agents generated the natural-language proof and the Lean development. The proof is marked `COMPLETE`. The `gpt-6.2-sol` model family handled the natural-language proof, reviews, and proof design. All 21 Lean nodes were passed by `gpt-6.1-terra`. Claude Code orchestrated the runs.
- No human has reviewed either proof. The natural-language proof passed two reviews by LLM referees of the same model family and a claim audit.
- The probe passed its gate with verdict `SUSPECT`, zero pieces of evidence of defects, and one untested category. The probes did not settle whether the affirmative order-98 statement was true. The verdict records that gap. Fidelity was rated `FAITHFUL` with high confidence.
- Comparator reported `OK` on Lean 4.36.0 with `lake comparator --paranoid --inadvisably-no-sandbox` and sandboxing disabled. The 1,177-line Lean development has no `sorry` and uses only `propext`, `Classical.choice`, and `Quot.sound`. The assembly check reported `OK` for 38 declarations.
- Limited searches of the web, arXiv, and GitHub during initial screening found no earlier proof.

## Layout

- `Challenge.lean`, `Solution.lean`, and `comparator.json` give the benchmark statement, its proof, and the Comparator configuration.
- `F12658i13` contains `Defs.lean`, the 21 proof nodes, and `Final.lean`, which assembles the witness and the main existence proof.

Build with `lake build` using Lean `v4.36.0` and Mathlib `v4.36.0` as specified in `lean-toolchain` and `lakefile.toml`.

License is Apache-2.0.
