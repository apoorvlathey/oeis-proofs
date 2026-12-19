# What does a bit count?

[Mikhail Kurkov's formula](https://oeis.org/history?seq=A007549) for [OEIS A007549](https://oeis.org/A007549) becomes a counting rule once we know what its bits mean.

Take a connected graph with labels $1,\ldots,n$ and root $1$. Labels increase along shortest paths away from the root. Vertices at the same distance may be adjacent. A block is a maximal connected subgraph with at least two vertices that stays connected when any one vertex is deleted. Each block must be complete. An edge joining two otherwise separated pieces counts as a block.

**For $n\ge2$, list the largest label in each block.** The label $n$ is always present. Put a bit at position $k$ precisely when $k+2$ is among the other maxima. Write position zero at the right. This uses $n-2$ bits.

## Why does the word `10` count five graphs?

With four vertices, 4 is always a block maximum. The **right bit** records whether 2 is a maximum, and the **left bit** records whether 3 is one. A 1 means yes and a 0 means no. So `10` asks for maxima 3 and 4, leaving out 2. Its numerical value is $1\cdot 2+0\cdot 1=2$. That is why we are computing $b(2)$.

Begin with the edge joining 1 and 2. There are three ways to add vertex 3. Join it to both endpoints to make a triangle, or join it to just one endpoint to make one of two trees. The triangle has one block with maximum 3, giving word `0`. Each tree has two blocks, one for each edge. Its maxima are 2 and 3, giving word `1`.

[Figure 1 on page 3 of the paper](paper.pdf#page=3) shows all five ways to insert 4 and obtain `10`.

1. **From the triangle, `0` becomes `10` in three ways.** Join 4 to just one of 1, 2 or 3. The triangle still has maximum 3. The new edge has maximum 4. Attaching to different labels gives three distinct graphs.
2. **From either tree, `1` becomes `10` in one way.** We need to remove 2 from the list of maxima while keeping 3. Join 4 to both ends of the edge joining 1 and 2. That edge becomes a triangle with maximum 4. The other edge, joining 3 to either 1 or 2, keeps maximum 3. This works once for each of the two trees.

Deleting 4 recovers the starting graph. The three results from the triangle and the two from the trees are therefore distinct, giving $b(2)=3b(0)+b(1)=3\cdot1+2=5$.

| Word | Block maxima | How to insert 4 | Count |
| --- | --- | --- | ---: |
| `00` | 4 | Join 4 to all three vertices of the triangle. | 1 |
| `01` | 2, 4 | In either tree, enlarge the edge containing 3 to a triangle. | 2 |
| `10` | 3, 4 | Use the two cases above. | 3 + 2 = 5 |
| `11` | 2, 3, 4 | In either tree, attach 4 as a leaf at any of three vertices. | 2 × 3 = 6 |

Every graph has just one word, so the total is $a_4=1+2+5+6=14$. We will show that on $m+2$ vertices the number of graphs with word $j$ is exactly Kurkov's $b(j)$ for every $0\le j<2^m$.

## Kurkov's recurrence

Write $S(j)$ for the set of positions of the ones in $j$. The initial value is $b(0)=1$. For $0\le j<2^m$,

$$
b(2^m+j)=(m+2)b(j)+\sum_{\substack{0\le k<m\\k\notin S(j)}} b(j+2^k).
$$

This is the original formula with the leading bit separated off. In $2^m+j$, the leading position is $m$, deleting that bit leaves $j$, and the factor $1-R$ in the formula selects exactly the lower zero bits. Setting one of them never carries. All the arguments on the right are less than $2^m$.

## Why the largest vertex can be removed

Make a tree with one node for every block and one for every vertex, joining a block to each of its members. It is connected. Two blocks cannot share two vertices, and a cycle of blocks through distinct joining vertices is impossible. In either case their union would stay connected after one deletion, contradicting maximality.

In each block, the member toward the root is the parent. The others are its children. A shortest path goes directly from the parent to a child in each clique along its route. The parent is therefore smaller than every child. Each nonroot vertex is a child in one block only. This proves that distinct blocks have distinct maxima.

The largest vertex cannot be a parent, so it lies in exactly one block. Delete it. An edge disappears, or a larger clique shrinks by one vertex. The two inverse moves are to attach a new leaf at any old vertex, or to join the new vertex to all the members of a single existing block. Its neighbors determine the move uniquely.

## Count the predecessors

Start with the unique edge on two vertices and its empty word. Suppose the counts for words of length $m$ are $b(j)$. Write $n=m+2$ and insert $n+1$. The new leading bit records whether $n$ is **still** a block maximum.

| New leading bit | How the graph grew | Old word | Number of choices per predecessor |
| --- | --- | --- | ---: |
| 0 | Enlarge the block with maximum $n$ | $j$ | 1 |
| 1 | Attach a new leaf | $j$ | $m+2$ |
| 1 | Enlarge a block with maximum $k+2<n$ | $j+2^k$ | 1 for each eligible $k$ |

Here $j$ consists of the lower $m$ bits of the new word. In the last row, the old maximum $k+2$ disappears, so its position must be a zero of $j$. Conversely, restoring that bit identifies exactly one block in each predecessor. The first row explains why adding a leading zero leaves the count unchanged. The last two rows give precisely the recurrence. This proves the claim by induction.

Every graph has one word. Summing the counts proves

$$
a_1=1,\qquad a_n=\sum_{j=0}^{2^{n-2}-1}b(j)\quad(n\ge2).
$$

## Why Hamming weight appears

A word with $q$ ones describes a graph with $q+1$ blocks. Define $P_m(x)=\sum_{0\le j<2^m}b(j)x^{|S(j)|}$. In the last row of the predecessor table, the map $(j,k)\mapsto(j+2^k,k)$ is a bijection from a word with a chosen zero to a word with a chosen one. Clearing the chosen bit is its inverse. A word with $q$ ones therefore contributes $q$ times, giving the term $xP_m'(x)$. In all,

$$
P_0=1,\qquad P_{m+1}=(1+(m+2)x)P_m+xP_m'.
$$

The block-count polynomial is $xP_m$ on $m+2$ vertices. Its coefficients are row $m+1$ of [Chapoton's A078341](https://oeis.org/A078341), starting with row zero.

See the [paper](paper.pdf) for the historical references, further interpretations, weighted extension and disclosure of AI assistance. The [verification guide](verification/README.md) distinguishes the Lean theorems from the written arguments and finite tests.
