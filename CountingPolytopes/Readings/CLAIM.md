# Printed statements and the Lean theorems that a reader compared with them

This file and `STATEMENTS.lean.txt` are what the reader of `READING.md` had: the printed text and the Lean statements with all their definitions, and no proof. The reading was done on 28 December 2026. The same reading had four items (1 to 4) on another paper of the author; they are left out here, so the numbers start with 5. Nothing else is changed, except that the words "Paper 6" (the number of this paper in that reading) are left out.

The printed text is copied from the TeX source. The Lean text of each item is, up to spaces and line breaks, the text of the named file. The files under `CountingPolytopes/Remarks/` and `Library/` did not change between the tags `counting-polytopes-v1` and `counting-polytopes-v1.1`.

# Projective uniqueness and the number of convex polytopes

TeX commands: `\RR` is the real numbers. `\ref{thm:count}` is Theorem 1.1, `\ref{thm:simplicial}` is Theorem 5.11, `\ref{prop:labels}` is Proposition 5.6, `\ref{prop:givenfield}` is Proposition 6.1, `\ref{tab:const}` is Table 1.1. `\cite{PPS}` is Padrol, Philippe and Santos, and `\cite{Al}` is Alon.

## Printed definitions and cited theorems

Section 2:

```tex
We write a point $p\in\RR^d$ as the vector $(1,p)\in\RR^{d+1}$, and we allow a positive factor. A \emph{form} is a linear form on $\RR^{d+1}$. In this language a $d$-polytope $P$ with vertex vectors $x_v$ is \emph{projectively unique} if the following holds. For each polytope $Q$ and each isomorphism from the face lattice of $P$ to the face lattice of $Q$, there are a linear bijection $g$ and numbers $c_v>0$ such that $c_vg(x_v)$ is the vertex vector of the vertex of $Q$ that corresponds to $v$.
```

Section 5.6:

```tex
A \emph{labelled type} of $d$-polytopes with $N$ vertices is a combinatorial type together with a numbering of the vertices by $1,\dots,N$, and two of them are equal if the numbering induces an isomorphism of the face lattices.
```

Section 1:

```tex
where $u(d,N)$ is the number of types of projectively unique $d$-polytopes with $N$ vertices.
```

```tex
Alon proved for all $d$-polytopes that the number of labelled types is at most $N^{(d^2+\varepsilon)N}$ for each $\varepsilon>0$ and all large $N$ \cite[Theorem~5.1]{Al}.
```

```tex
Padrol, Philippe and Santos proved that for each fixed $d>3$ there are at least $(N!)^{d-2-o(1)}$ labelled types \cite[Theorem~1.1]{PPS}.
```

Table 1.1:

```tex
\caption{Constants $c$ in bounds $N^{(c\pm\varepsilon)N}$ for types without labels. The first two rows are lower bounds and the last one is an upper bound. The first row counts all $d$-polytopes; it is the bound of \cite{PPS} for labelled types, divided by $N!$. The second row holds for the projectively unique types and, by Theorem~\ref{thm:simplicial}, also for the simplicial ones. The last row is an upper bound for all $d$-polytopes; it follows from the theorem of Alon and Proposition~\ref{prop:labels}.}\label{tab:const}
\begin{tabular}{lrrrrrrrr}
\toprule
$d$ & $4$ & $5$ & $6$ & $7$ & $8$ & $9$ & $10$ & $11$\\
\midrule
$d-3$, from \cite{PPS} & $1$ & $2$ & $3$ & $4$ & $5$ & $6$ & $7$ & $8$\\
$d(\lfloor d/2\rfloor-1)$, Theorem~\ref{thm:count} & $4$ & $5$ & $12$ & $14$ & $24$ & $27$ & $40$ & $44$\\
$d^2-1$, from \cite{Al} & $15$ & $24$ & $35$ & $48$ & $63$ & $80$ & $99$ & $120$\\
\bottomrule
\end{tabular}
```

## Item 5

Label: Section 1, the constant for even and for odd d

Printed statement:

```tex
The constant $d(\lfloor d/2\rfloor-1)$ is $d(d-2)/2$ for even $d$ and $d(d-3)/2$ for odd $d$.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/TypeBounds.lean

Theorem: `CountingPolytopes.TypeBounds.constants`

## Item 6

Label: Section 1, display (1.2)

Printed statement:

```tex
For each $d\ge4$, each $\varepsilon>0$ and all large $N$ we have
\begin{equation}\label{eq:both}
N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}\ \le\ u(d,N)\ \le\ N^{(d^2-1+\varepsilon)N} ,
\end{equation}
where the second inequality uses \cite[Theorem~5.1]{Al}.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/Display12.lean

Theorem: `CountingPolytopes.TypeBounds.display_1_2_printed`

## Item 7

Label: Section 1, display (1.2), the first inequality

Printed statement:

```tex
For each $d\ge4$, each $\varepsilon>0$ and all large $N$ we have
\begin{equation}\label{eq:both}
N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}\ \le\ u(d,N)\ \le\ N^{(d^2-1+\varepsilon)N} ,
\end{equation}
where the second inequality uses \cite[Theorem~5.1]{Al}.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/TypeBounds.lean

Theorem: `CountingPolytopes.TypeBounds.lower`

## Item 8

Label: Section 1, display (1.2), the second inequality

Printed statement:

```tex
For each $d\ge4$, each $\varepsilon>0$ and all large $N$ we have
\begin{equation}\label{eq:both}
N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}\ \le\ u(d,N)\ \le\ N^{(d^2-1+\varepsilon)N} ,
\end{equation}
where the second inequality uses \cite[Theorem~5.1]{Al}.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/LabelledTypes.lean

Theorem: `CountingPolytopes.Labelled.unique_types_upper`

## Item 9

Label: Section 1, the order of the logarithm

Printed statement:

```tex
Therefore $\log u(d,N)$ has the order $N\log N$ for each $d\ge4$.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/TypeBounds.lean

Theorem: `CountingPolytopes.TypeBounds.log_order`

## Item 10

Label: Section 1, the growth of the constant with d

Printed statement:

```tex
So the constant $d-3$ is replaced by $d(\lfloor d/2\rfloor-1)$, which is larger for each $d\ge4$. Like the constant $d^2-1$ in the upper bound, it grows quadratically with $d$ and not only linearly.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/TypeBounds.lean

Theorem: `CountingPolytopes.TypeBounds.constants_quadratic`

## Item 11

Label: Section 1, the comparison with the published lower bound

Printed statement:

```tex
Theorem~\ref{thm:count} is also a lower bound for the number of \emph{all} $d$-polytopes with $N$ vertices. The best such bound by other authors that we know is $N^{(d-3-\varepsilon)N}$; it follows from a theorem of Padrol, Philippe and Santos \cite[Theorem~1.1]{PPS}. So the constant $d-3$ is replaced by $d(\lfloor d/2\rfloor-1)$, which is larger for each $d\ge4$.
```

```tex
Each type has at most $N!$ labellings. So there are at least $N^{(d-3-\varepsilon)N}$ types without labels for all large~$N$.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/TypeBounds.lean

Theorem: `CountingPolytopes.TypeBounds.larger_bound`

## Item 12

Label: abstract, the comparison with the published lower bound

Printed statement:

```tex
These types alone improve the best lower bound by other authors that we found in print for the number of all $d$-polytopes, which has the constant $d-3$ in place of $d(\lfloor d/2\rfloor-1)$.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/TypeBounds.lean

Theorem: `CountingPolytopes.TypeBounds.larger_number`

## Item 13

Label: Section 1, the quotient of the two constants

Printed statement:

```tex
The quotient of the constants in the second and the third row tends to $\frac12$ as $d$ grows; here $N$ goes to infinity first, for fixed~$d$.
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/SmallRemarks.lean

Theorem: `CountingPolytopes.SmallRemarks.about_one_half`

## Item 14

Label: Table 1.1, the numbers

Printed statement:

```tex
\caption{Constants $c$ in bounds $N^{(c\pm\varepsilon)N}$ for types without labels. The first two rows are lower bounds and the last one is an upper bound. The first row counts all $d$-polytopes; it is the bound of \cite{PPS} for labelled types, divided by $N!$. The second row holds for the projectively unique types and, by Theorem~\ref{thm:simplicial}, also for the simplicial ones. The last row is an upper bound for all $d$-polytopes; it follows from the theorem of Alon and Proposition~\ref{prop:labels}.}\label{tab:const}
\begin{tabular}{lrrrrrrrr}
\toprule
$d$ & $4$ & $5$ & $6$ & $7$ & $8$ & $9$ & $10$ & $11$\\
\midrule
$d-3$, from \cite{PPS} & $1$ & $2$ & $3$ & $4$ & $5$ & $6$ & $7$ & $8$\\
$d(\lfloor d/2\rfloor-1)$, Theorem~\ref{thm:count} & $4$ & $5$ & $12$ & $14$ & $24$ & $27$ & $40$ & $44$\\
$d^2-1$, from \cite{Al} & $15$ & $24$ & $35$ & $48$ & $63$ & $80$ & $99$ & $120$\\
\bottomrule
\end{tabular}
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/SmallRemarks.lean

Theorem: `CountingPolytopes.SmallRemarks.table_1_1`

## Item 15

Label: Table 1.1 with its caption

Printed statement:

```tex
\caption{Constants $c$ in bounds $N^{(c\pm\varepsilon)N}$ for types without labels. The first two rows are lower bounds and the last one is an upper bound. The first row counts all $d$-polytopes; it is the bound of \cite{PPS} for labelled types, divided by $N!$. The second row holds for the projectively unique types and, by Theorem~\ref{thm:simplicial}, also for the simplicial ones. The last row is an upper bound for all $d$-polytopes; it follows from the theorem of Alon and Proposition~\ref{prop:labels}.}\label{tab:const}
\begin{tabular}{lrrrrrrrr}
\toprule
$d$ & $4$ & $5$ & $6$ & $7$ & $8$ & $9$ & $10$ & $11$\\
\midrule
$d-3$, from \cite{PPS} & $1$ & $2$ & $3$ & $4$ & $5$ & $6$ & $7$ & $8$\\
$d(\lfloor d/2\rfloor-1)$, Theorem~\ref{thm:count} & $4$ & $5$ & $12$ & $14$ & $24$ & $27$ & $40$ & $44$\\
$d^2-1$, from \cite{Al} & $15$ & $24$ & $35$ & $48$ & $63$ & $80$ & $99$ & $120$\\
\bottomrule
\end{tabular}
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/TableBounds.lean

Theorem: `CountingPolytopes.TableBounds.table_1_1_bounds`

## Item 16

Label: Table 1.1, the three bounds for each d

Printed statement:

```tex
\caption{Constants $c$ in bounds $N^{(c\pm\varepsilon)N}$ for types without labels. The first two rows are lower bounds and the last one is an upper bound. The first row counts all $d$-polytopes; it is the bound of \cite{PPS} for labelled types, divided by $N!$. The second row holds for the projectively unique types and, by Theorem~\ref{thm:simplicial}, also for the simplicial ones. The last row is an upper bound for all $d$-polytopes; it follows from the theorem of Alon and Proposition~\ref{prop:labels}.}\label{tab:const}
\begin{tabular}{lrrrrrrrr}
\toprule
$d$ & $4$ & $5$ & $6$ & $7$ & $8$ & $9$ & $10$ & $11$\\
\midrule
$d-3$, from \cite{PPS} & $1$ & $2$ & $3$ & $4$ & $5$ & $6$ & $7$ & $8$\\
$d(\lfloor d/2\rfloor-1)$, Theorem~\ref{thm:count} & $4$ & $5$ & $12$ & $14$ & $24$ & $27$ & $40$ & $44$\\
$d^2-1$, from \cite{Al} & $15$ & $24$ & $35$ & $48$ & $63$ & $80$ & $99$ & $120$\\
\bottomrule
\end{tabular}
```

Unit: repository counting-polytopes-lean, tag counting-polytopes-v1, file CountingPolytopes/Remarks/TableBounds.lean

Theorem: `CountingPolytopes.TableBounds.bounds`
