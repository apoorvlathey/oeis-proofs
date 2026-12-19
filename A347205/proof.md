# How four sequences come from one binary rule

**Apoorv Lathey**

In [OEIS A347205](https://oeis.org/A347205), Mikhail Kurkov proposed four ways to obtain familiar counting sequences by adding up the weights of binary words. Each uses the same rule with a different choice of two numbers, $p$ and $q$.

## How much is a word worth?

Write the most significant bit on the left. Leading zeros let us list every word of a fixed length, from all zeros to all ones. They leave its weight unchanged. Write $b(k)$ for the weight of the word representing $k$.

1. Zero has weight 1. This includes the empty word.
2. If the word ends in 1, drop that bit. The weight stays the same.
3. If a positive word ends in 0, drop that zero and make two copies of the remaining word. Keep the first copy. On the second copy, change its rightmost 1 to 0. Multiply the first weight by $p$ and the second by $q$, then add.

In symbols, let $c(k)=k-2^{\nu_2(k)}$ clear the rightmost one of $k>0$. Here $\nu_2(k)$ is the [largest exponent $e$ such that $2^e$ divides $k$](https://oeis.org/A007814). The rule is

$$
b(0)=1,\qquad b(2k+1)=b(k)\quad (k\ge0),\qquad
b(2k)=p b(k)+q b(c(k))\quad(k>0).
$$

## Why does 110 have weight 5?

Take $p=2$ and $q=1$. In the word 110, drop the last zero. That gives 11. Clearing the rightmost one in a second copy of 11 gives 10. [Figure 1 in the paper](paper.pdf#page=2) follows both branches.

- The word 11 has weight 1 because we can drop both ones in succession.
- For 10, the two smaller words are 1 and 0. Both weigh 1, so $b(2)=2\cdot1+1\cdot1=3$.
- Consequently $b(6)=2b(3)+b(2)=2\cdot1+3=5$.

| Word | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Weight | 1 | 1 | 3 | 1 | 7 | 3 | 5 | 1 |

The sum is 22, the large Schröder number at index 3. Run `python3 -I examples/check.py 2 1 3` from this directory to reproduce the row. Interchanging the multipliers changes the weight of 110 to 7. We will see why the sum stays 22.

## The common proof

Let $S_n(p,q)$ be the sum over all $2^n$ words of length $n$. We use a formal power series $S(x)=\sum_{n\ge0}S_n(p,q)x^n$ to keep the different lengths separate. The coefficient of $x^n$ stores exactly the answer at length $n$. No convergence is needed.

The obstacle is the second copy in the rule for a final zero. It can lead to several successive clearings. Keep all of them in a polynomial $J_k$ with one factor of $z$ per clearing. Define

$$
A=1+(p-1)z,\quad B=1+(q-1)z,\quad D=(1+pz)(1+qz),
$$

$$
J_0=1,\qquad J_k=A b(k)+q z J_{c(k)}\quad(k>0).
$$

Each clearing removes a one, so this always stops. For example, clearing 110 repeatedly gives 100 and then 000. Thus $J_6=A b(6)+qz A b(4)+q^2z^2$.

### Pair the children

Every word representing $k$ has two children, obtained by appending 0 or 1. Their indices are $2k$ and $2k+1$. We first claim

$$
(1+pz)J_k=A b(k)+z J_{2k}.
$$

At zero the claim reads $1+pz=A+z$. This explains the choice of $A$. For $k>0$ let $h=c(k)$. Doubling simply moves the bits left, so $c(2k)=2h$. The claim at the smaller index $h$ gives

$$
\begin{aligned}
(1+pz)J_k
&=A b(k)+z\big(p A b(k)+q(1+pz)J_h\big)\\
&=A b(k)+z\big(A(p b(k)+q b(h))+qzJ_{2h}\big)\\
&=A b(k)+zJ_{2k}.
\end{aligned}
$$

This proves the claim by induction. On the odd side, $c(2k+1)=2k$, so $J_{2k+1}=A b(k)+qzJ_{2k}$. Multiply the claim by $1+qz=B+z$ and collect terms. We get

$$
D J_k=A B b(k)+z(J_{2k}+J_{2k+1}).
$$

### Make the intermediate rows cancel

Write $L_n(z)=\sum_{0\le k<2^n}J_k(z)$. The two children of each word, taken together over one row, give the whole next row. Hence

$$
D L_n=A B S_n+z L_{n+1},\qquad L_0=1.
$$

Choose the power series $G=xD(G)=x(1+pG)(1+qG)$. This determines each coefficient from earlier ones because of the factor $x$. Substituting $z=G$ makes the factor of $L_{n+1}$ exactly $x$ times the factor of $L_n$. Multiply each row by $x^n$ and add the first $N$ rows. All intermediate terms cancel, giving

$$
A(G)B(G)\sum_{n=0}^{N-1} S_n x^n=D(G)(1-x^N L_N(G)).
$$

For any desired coefficient choose $N$ larger than its degree. The last term then contributes nothing. Since $A(G)$ and $B(G)$ start with 1, we obtain

$$
S(x)=\frac{(1+pG)(1+qG)}
{(1+(p-1)G)(1+(q-1)G)} .
$$

Both this formula and the equation determining $G$ are symmetric in $p$ and $q$. That explains the unchanged total.

## Reading off the four answers

### When $q=1$

Put $Y=xS$. The two equations above give $Y=G/(1+(p-1)G)$. Solving for $G$ and substituting back gives

$$
Y(1-(p-1)Y)=x(1+Y)(1-(p-2)Y).
$$

**At $(2,1)$ we get [A006318](https://oeis.org/A006318) at index $n$.** The equation becomes $S=1+xS+xS^2$. A large Schröder path goes from $(0,0)$ to $(n,n)$ using east, north and northeast steps without going above the diagonal. The empty path gives 1. A northeast first step leaves one smaller path. An east first step starts an excursion ending at the first return to the diagonal. There is one translated path inside this excursion and another after it. These are the terms $xS$ and $xS^2$. The equation determines every coefficient.

For size three, the northeast choice gives 6 paths. The two smaller paths in the east case have sizes totaling two and give $1\cdot6+2\cdot2+6\cdot1=16$ possibilities. This recovers $6+16=22$.

**At $(3,1)$ we get [A108524](https://oeis.org/A108524) at index $n+1$.** Now $Y=x+(2-x)Y^2$. Christian G. Bower counts ordered rooted trees by generators, which are leaves and vertices with exactly one child. A tree with $\ell$ leaves has at most $\ell-1$ branching vertices, so fixed generator counts give finite sets of trees. A leaf, a unary root, or an ordered list of at least two subtrees gives the series equation

$$
P=x+xP+\frac{P^2}{1-P}.
$$

This simplifies to $P=x+(2-x)P^2$. Both $P$ and $Y$ start with zero and their higher coefficients are uniquely determined, so $P=Y=xS$. The factor $x$ explains the offset. At $n=0$ the tree has one generator, a single leaf.

### When $p=q=d$

Write $C(u)=1+u C(u)^2$ for the ordinary Catalan series. Since $1+dG=1+dx(1+dG)^2$, we have $1+dG=C(dx)$. Substituting gives

$$
S(x)=U_d(x)^2,\qquad U_d(x)=\frac{1}{1-x C(dx)} .
$$

A Dyck path goes up and down in unit steps, stays at or above ground, and ends on the ground. Its size is the number of up steps. Give each up step starting above ground one of $d$ colors. David Callan described the two-color case in [A064062](https://oeis.org/A064062). A first-return excursion has an uncolored initial rise, a Dyck path whose rises are all colored, and a final down step. This contributes $xC(dx)$. A sequence of such excursions gives $U_d$. Squaring counts ordered pairs of combined size $n$.

- **At $(2,2)$ we get [A115197](https://oeis.org/A115197) at index $n$.** Wolfdieter Lang defines this as the self-convolution of [A064062](https://oeis.org/A064062), whose series is $U_2$.
- **At $(3,3)$ we get [A116867](https://oeis.org/A116867) at index $n$.** Lang uses the self-convolution of [A064063](https://oeis.org/A064063), whose series is $U_3$.

The empty path and the pair of empty paths also give 1 at size zero. This accounts for every boundary case.

## Context and verification

The [paper](paper.pdf) gives a second proof and relates the same generating function to [earlier work on the exclusion process](https://arxiv.org/abs/0706.1678). The [verification guide](verification/README.md) describes what Lean proves, which interpretations are written arguments and how to repeat the checks. OpenAI Codex and parallel AI agents assisted with the mathematics, source research, writing, formalization and tests.
