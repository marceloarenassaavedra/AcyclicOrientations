# A finite proof for approximately counting acyclic orientations

Let $A(G)$ denote the number of acyclic orientations of a finite multigraph $G$. The key step is a discrete Poincaré inequality for a Markov chain on flags. These notes prove the inequality and explain how it leads to an estimator. The [certificate guide](CERTIFICATE.md) maps the paper to the Lean declarations, and the [cost model](COST.md) explains how the computation is charged. The symbols $n,M,h$ in these notes correspond to $r,N,b$ in Sections 3 and 5 of the paper.

The sections in these notes are numbered independently of the paper. The [certificate guide](CERTIFICATE.md) uses the paper’s numbering.

## 1. Flags and the heat-bath chain

Let $H$ be a connected loopless multigraph with $m$ edges and $r+1$ vertices. The closure of an edge set adds every edge of $H$ whose endpoints are already connected by edges in the set. A *flat* is a set equal to its closure. A *complete flag* is a chain

$$
\varnothing=F_0\subsetneq F_1\subsetneq\cdots\subsetneq F_r=E(H)
$$

in which each step adds an edge and takes the closure. Each step merges two components. Write $A_i=|F_i|$ and $\Delta_i=A_i-A_{i-1}$. The weight of a flag and its probability under the target law are

$$
 w=\prod_{i=1}^r\frac{\Delta_i}{A_i},\qquad
 \pi=\frac{w}{\sum w}.
$$

Through the end of Section 5 we assume $r\ge2$, so $m\ge r\ge2$. Put $k=r-1$. At each step the chain chooses a site $i\in\{1,\ldots,k\}$ uniformly and resamples $F_i$ according to $\pi$ conditional on all other levels. We call the set of flags with those other levels fixed an $i$-fibre. The transition operator is $P=k^{-1}\sum_i P_i$, where $P_i$ is the corresponding conditional expectation. We will prove

$$
 \operatorname{Var}_\pi(f)\le 16 k m^3\,\langle f,(I-P)f\rangle_\pi. \tag{1}
$$

## 2. An auxiliary measure and its rates

Put $\eta=1/(4m^2)$ and $q(t)=t-\eta t^2$. Define

$$
 \widetilde w=\prod_i\frac{\Delta_i}{q(A_i)},\qquad
 \mu=\frac{\widetilde w}{\sum\widetilde w},\qquad
 c_i=\frac{q(A_i)}{\Delta_i\Delta_{i+1}}.
$$

Since $r\le m$, we have

$$
 1\ge \frac{w}{\widetilde w}=\prod_i(1-\eta A_i)
 \ge 1-\eta\sum_i A_i\ge \tfrac34.
$$

Also, $0<c_i\le m$. The product $\mu c_i$ is constant on each $i$-fibre because the varying factors at levels $i,i+1$ cancel. Let $U_i$ be the **uniform** average on that fibre. It is the orthogonal projection onto functions constant on each $i$-fibre for the weights $\mu c_i$. Thus $D_i f=c_i(f-U_i f)$ defines a self-adjoint positive semidefinite operator on $L^2(\mu)$. For $D=\sum_i D_i$ we obtain

$$
 \langle f,Df\rangle_\mu=\sum_i\mathbb E_\mu[c_i(f-U_i f)^2]. \tag{2}
$$

The kernel of $D$ consists of the constant functions. By (2), it suffices to show that we can transform any flag into any other by changing one level at a time. Suppose the two flags already agree through $F_\ell$. Choose an edge $e$ that generates the desired next level over $F_\ell$. If $e$ first appears in $F_h$ with $h>\ell+1$, replace $F_{h-1}$ by the closure of $F_{h-2}\cup\{e\}$. This gives a valid intermediate flat because it merges two components of $F_{h-2}$ that belong to the same component of $F_h$. Repeating the change brings $e$ to level $\ell+1$ and preserves the agreed prefix. Continuing in this way yields the target flag.

## 3. Splitting the diagonal terms

At site $i$, write $p=A_{i-1}$, $a=\Delta_i$ and $d=\Delta_{i+1}$. We assign to the right and left neighbours the respective fractions of $(D_i f)^2$ given by

$$
 \beta_i=\frac{a\,q(p+a+d)}{(a+d)q(p+a)},\qquad
 \gamma_i=\frac{d\,q(p)}{(a+d)q(p+a)}.
$$

Both fractions are nonnegative. Expanding the quadratic $q$ gives

$$
 (1-\beta_i-\gamma_i)c_i=\eta. \tag{3}
$$

For $|i-j|>1$, fix all levels except $i,j$. The choices at these two levels form a Cartesian product because the levels constraining each choice remain fixed. Also, $\mu c_i c_j$ is constant on that product. Under the uniform law on the product, $U_i,U_j$ are commuting orthogonal projections. The inner product of $(I-U_i)f$ and $(I-U_j)f$ equals the squared norm of $(I-U_i)(I-U_j)f$. Hence $\langle D_i f,D_j f\rangle_\mu\ge0$.

For consecutive levels we will prove

$$
 \mathbb E_\mu[\beta_i(D_i f)^2+\gamma_{i+1}(D_{i+1}f)^2+
 2(D_i f)(D_{i+1}f)]\ge0. \tag{4}
$$

## 4. The rank-three interval

Fix all levels except $i,i+1$. In the interval between $F_{i-1}$ and $F_{i+2}$, call the possible first intermediate flats $x$ *points* and the possible second intermediate flats $y$ *lines*. The flags in this fibre correspond exactly to incident pairs $x\subseteq y$. After contracting the components of $F_{i-1}$, the points correspond to parallel classes of edges. Choosing one edge from each of two distinct classes reduces the number of components by two. The closure of the two classes therefore determines the unique line through the two points. We can complete any partial chain by adding edges of the upper flat that still join distinct components.

Measure sizes relative to the lower flat. Let $a_x$, $b_y$ and $c$ be the sizes of a point, a line and the upper flat, respectively. The parallel classes partition the edges, so

$$
 c=\sum_x a_x,\qquad b_y=\sum_{x\subseteq y}a_x .
$$

For each incidence, $0<a_x<b_y<c$. Write $a=a_x$, $b=b_y$. The three increments are $a,b-a,c-b$. Let $s_x$ denote the uniform average of $f_{xy}$ over lines through $x$, and let $t_y$ denote the uniform average over points on $y$. Thus $U_i f=t_y$ and $U_{i+1}f=s_x$.

On this fibre $\mu$ is proportional to

$$
 \frac{a(b-a)(c-b)}{q(p+a)q(p+b)},\qquad p=|F_{i-1}|.
$$

Multiplication by $c_i c_{i+1}$ leaves $1/(b-a)$ with the same constant of proportionality. Substituting $\beta_i,\gamma_{i+1}$ as well, we find that the contribution of this fibre to the left side of (4) is that positive constant times the sum over incidences of

$$
 Q=\frac{c-b}{b(b-a)}(f-t)^2+
 \frac{a}{(c-a)(b-a)}(f-s)^2+\frac{2(f-t)(f-s)}{b-a},
$$

where we abbreviate $f=f_{xy}$, $s=s_x$, $t=t_y$. An individual summand can be negative. To control the sum, we use the identity

$$
\begin{aligned}
 Q={}&\frac{c+b-a}{cb(c-a)(b-a)}
       \big(cf-(c-a)t-bs\big)^2\\
 &+\frac{2t}{b}(f-t)+\frac{2s}{c-a}(f-s)\\
 &+\frac1c\left(\frac{c-b}{c-a}s^2+\frac ab t^2-2ts\right).
\end{aligned} \tag{5}
$$

Expanding the squares verifies the identity. The second line sums to zero by the definitions of the two averages.

Let $d_x$ be the number of lines through $x$ and put $S_y=\sum_{x\subseteq y}s_x$. Since every pair of distinct points lies on exactly one line,

$$
 \sum_{y\supseteq x}(c-b_y)=(d_x-1)(c-a_x),\qquad
 \sum_y S_y^2=\sum_x(d_x-1)s_x^2+\left(\sum_x s_x\right)^2.
$$

Thus the sum of the last line of (5) is

$$
 \frac1c\left(\sum_y(t_y-S_y)^2-\left(\sum_x s_x\right)^2\right).
$$

Subtract the average of the $s_x$ from every value of $f$ on this fibre. This preserves $Q$ and makes $\sum_x s_x=0$. Applying (5) to the shifted values leaves only sums of squares with positive coefficients. This proves (4).

## 5. The spectral gap

Expand $\|Df\|_\mu^2$. Group each consecutive pair with the two diagonal fractions in (4). The terms from nonconsecutive pairs and the unused fractions at the ends are nonnegative. By (3) and (2),

$$
 \|Df\|_\mu^2\ge\sum_i\mathbb E_\mu[(1-\beta_i-\gamma_i)(D_i f)^2]
 =\eta\langle f,Df\rangle_\mu .
$$

Every positive eigenvalue of $D$ is at least $\eta$. The connectivity argument in Section 2 shows that only constants lie in the kernel. Thus $\eta\,\operatorname{Var}_\mu f\le\langle f,Df\rangle_\mu$.

The density ratios between $\pi$ and $\mu$ are bounded by $4/3$ in both directions. We use the looser bound of two to match the formal proof. The average $U_i f$ minimizes the squared error on each fibre for the weights $\mu c_i$. First expressing variance as the minimum squared error over constant approximations, then using $P_i f$ as a candidate on each fibre, we obtain

$$
 \operatorname{Var}_\pi f
 \le \frac2{\eta}\sum_i\mathbb E_\mu[c_i(f-P_i f)^2]
 \le \frac{4mk}{\eta}\langle f,(I-P)f\rangle_\pi .
$$

The identity $\langle f,(I-P)f\rangle_\pi=k^{-1}\sum_i\mathbb E_\pi[(f-P_i f)^2]$ follows from the fact that the $P_i$ are orthogonal projections. Substituting $\eta=1/(4m^2)$ gives (1).

## 6. From sampling to counting

Count the acyclic orientations of $H$ in which a root $u$ can reach every vertex. If $H$ has only one vertex, the empty orientation is the unique choice. Otherwise fix an edge $uv$. This edge points from $u$ to $v$ because an arc entering the root would complete a cycle. Let $W$ be the set of vertices reachable from $v$, including $v$ itself, and let $U$ be its complement. Then $u\in U$ and every edge of the cut points towards $W$. A path from $u$ to a vertex of $U$ stays in $U$.

For each fixed $W$, the orientations giving exactly that reachable set are in bijection with pairs of acyclic orientations of $H[U]$ and $H[W]$ rooted at $u$ and $v$, respectively. The inverse map directs the cut towards $W$. The edge $uv$ allows $u$ to reach $v$, and no cycle can cross the cut. Sum over the possible sets $W$. Exchanging $u$ and $v$ preserves the cuts and the pairs of orientations. By connectivity the count is independent of the root. Denote it by $Z(H)$. Averaging over the $m>0$ edges gives

$$
 Z(H)=\sum_{\{U,W\}}\frac{|E(U,W)|}{m} Z(H[U]) Z(H[W]),
$$

where the sum runs over bipartitions into two nonempty connected sides. The sum of the weights $w$ satisfies the same recurrence. The penultimate flat determines the bipartition, and the last factor is $|E(U,W)|/m$. The earlier steps interleave a flag from each side. Reading the flags backwards, choose which side to undo next with probability proportional to its current number of edges. Multiplying the individual weight factor by this probability gives the joint weight factor. The probabilities of all interleavings sum to one. With the single-vertex base case, induction gives $\sum w=Z(H)$.

To count acyclic orientations of $G$, return zero if it has a loop. Keep one edge from each parallel class, since all edges in a class must point in the same direction. If no edges remain, return one. Otherwise delete the $p$ edges of the simplified graph one at a time. At each stage, form the cone $H$ over the current graph $G'$ on $n$ vertices by adding a universal root. Then $r=n$ and $Z(H)=A(G')$, since all edges incident to the root must point away from it. For the next original edge $e$ use

$$
 X_e=\mathbf1_{\{F_1=\{e\}\}}\prod_{i=2}^r\frac{A_i}{A_i-1}.
$$

Flags with $F_1=\{e\}$ correspond to flags of $H/e$, retaining all edge multiplicities. The first step disappears and the remaining denominators decrease by one. The pointwise bound follows from $A_i\ge i$ and $\prod_{i=2}^r i/(i-1)=r$. Thus $0\le X_e\le r$ and $\mathbb E_\pi X_e=Z(H/e)/Z(H)$. The graph $H/e$ is the cone over $G'/e$ up to parallel edges, which do not change the count. An acyclic orientation after deletion of $e$ admits two acyclic extensions exactly when the endpoints are incomparable by reachability. Such orientations are in bijection with the acyclic orientations after contraction. Hence

$$
 R_e=\frac{A(G'-e)}{A(G')}=1-\mathbb E_\pi X_e\in[1/2,1].
$$

For $0<\varepsilon\le1$, take $\xi=\varepsilon/(8p)$, $M=\lceil16pn^2/\xi^2\rceil$ and $\delta=\xi/(2n)$. Each stage uses $M$ independent walks with total variation error at most $\delta$. Set $\widehat R_e=\max(1/2,1-\overline X_e)$, where $\overline X_e$ is the sample mean. The absolute bias of $\overline X_e$ relative to $\mathbb E_\pi X_e$ is at most $n\delta=\xi/2$, and its variance is at most $n^2/M$. The expected sum of squared deviations of the sample means from their own expectations is at most $pn^2/M$. If any deviation exceeds $\xi/2$ in absolute value, the sum exceeds $\xi^2/4$. This happens with probability at most $4pn^2/(M\xi^2)\le1/4$. On the complementary event all $p$ estimates have absolute error at most $\xi$, since clipping fixes the true ratios and cannot increase the error.

The product of the true ratios is $1/A(G)$. Set $\widehat A=1/\prod_e\widehat R_e$. Since $R_e$ and $\widehat R_e$ are both at least $1/2$, their ratio in either order is at least $1-2\xi$. Multiplying shows that both $\widehat A/A(G)$ and $A(G)/\widehat A$ are at least $(1-2\xi)^p\ge1-2p\xi=1-\varepsilon/4$. This gives the desired relative error because $(1-\varepsilon/4)(1+\varepsilon)\ge1$.

## 7. Finite budgets

In Sections 6 and 7 of these notes, $\varepsilon$ denotes the working tolerance $1/a$. The paper uses $\varepsilon$ for the requested tolerance $u/v$. For an input tolerance $u/v$ with integers $0<u\le v$, use $\varepsilon=1/a$ with $a=\lfloor(v+u-1)/u\rfloor$. Integer division gives $v\le ua<v+u$, so $\varepsilon\le u/v$ and $a\le 1+v/u$. The dividend uses at most one more bit than $v$. This reduction preserves the requested guarantee and the polynomial dependence on inverse accuracy.

At each stage set $B=16km^3$ and $L=1/\delta=16pna$. The integer budgets in [RuntimeDraw.lean](AO/RuntimeDraw.lean) are

$$
 M=16pn^2(8pa)^2,\qquad T=B(rm+L),\qquad h=kmTL.
$$

Run $M$ walks of $T$ steps using $h$ independent bits per step. These conservative bounds avoid computing logarithms. The total number of bits is $\sum_e M T_e h_e$, since $m$ decreases from one stage to the next.

An acyclic orientation can be recovered from the number of predecessors of each vertex. Indeed, along each arc the number of vertices that can reach the endpoint by a nonempty directed path strictly increases. Thus $A(G')\le r^r\le m^r$ at each stage. Every weight is at least $m^{-r}$, so $\pi_{\min}\ge m^{-2r}$. Starting at any single flag, the initial density relative to $\pi$, minus one, has $L^2(\pi)$ norm at most $m^r$. Since $P$ is an average of orthogonal projections, (1) places its spectrum on the mean-zero subspace in $[0,1-1/B]$. After $T$ steps the total variation distance to $\pi$ is at most $\tfrac12 m^r\exp(-T/B)\le\delta/2$, since $T/B\ge r\log m+\log L$.

Construct the initial flag by adding the root edges one at a time and taking closures. At each site test at most $m^2$ ordered pairs of edges to generate the intermediate flat and check that the second closure yields the upper level. Removing duplicates leaves at most $m$ choices. Within each fibre, assign weights proportional to $\Delta_i\Delta_{i+1}/A_i$. Averaging the $k$ distributions gives a row with at most $km$ outcomes. Order these outcomes and round their cumulative probabilities down to multiples of $2^{-h}$. Each individual probability changes by less than $2^{-h}$ because the two rounding errors have the same sign. Contraction of total variation under a Markov kernel bounds the additional error by $Tkm\,2^{-h}/2\le\delta/2$, using $h\le 2^h$. Together the mixing and rounding errors are at most $\delta$.

Given explicit lists of vertices and edges, computing closures by connectivity takes polynomial time. For the arithmetic, the denominators $A_i$ of a flag are distinct integers between one and $m$. Hence $m!\,w$ is an integer with $O(m\log(m+1))$ bits. Each local normalizing constant is a sum of at most $m$ such integers. A common denominator for the mixture of the $k$ distributions is $k$ times the product of their normalizing constants. Rounding adds at most $h$ bits to the numerator before division.

For the output, $C=(r+p)!$ serves as a common denominator for the observations. Let $D=MC$ and let $t_j$ be the sum of the observations at stage $j$ multiplied by $C$. The output is the pair of integers

$$
 \left((2D)^p,\ \prod_{j=1}^p (D+\max\{0,D-2t_j\})\right).
$$

Their quotient is the reciprocal of the product of the estimated ratios. Lean checks the integer sizes, the positivity of the denominator, the bit budget and the polynomial bound on the metered evaluation under the [table model](COST.md). The [executable function](AO/ExecRun.lean) and the metered evaluation return the same pair of integers on every bit tape.
