# Decision theory for contact budgets

The arguments are finite-menu results. They assume the schedule is held fixed when the response changes. See [scientific context](LITERATURE.md). The companion manuscript contains the proofs and empirical results.

## T1. A worst response that can be named

Let $h_a(c)$ be the number of ties with $c$ contacts and $M_a=\sum_c c h_a(c)>0$. Source-window draws can contribute repeated ties. For random blocks take expected counts before dividing by expected volume. Set

$$Y_a(k)=\sum_c h_a(c)\min(c,k)/M_a=1-L_a(k).$$

For concave nonnegative $\Psi$ on **all** nonnegative integers with $\Psi(0)=0,\Psi(1)=1$, the successive slopes $s_j$ decrease from one and cannot be negative without eventually forcing negative values. Put $w_j=s_j-s_{j+1}$ and $\alpha=\lim s_j$. Telescoping yields $\alpha+\sum w_j=1$ and $\Psi(c)=\alpha c+\sum w_j\min(c,j)$. Conversely these convex combinations have the required shape. On bounded support fold the linear term and all larger thresholds into the final column. Nonnegativity on a finite interval alone is insufficient.

Regret against the best action after identifying the response equals

$$R_a=\max_k C_{ak},\quad C_{ak}=\max_bY_b(k)-Y_a(k).$$

Indeed the supremum of each pairwise linear form on the simplex is its largest coefficient, attained by a capacity kernel. Maxima over competitors and columns commute. An action has zero regret exactly when it maximizes every column. A crossing between two inferior curves is irrelevant. Include one and every observed multiplicity. Each pairwise difference is affine between adjacent knots. Thus there is no rank truncation error. For restricted capacities include interval boundaries or evaluate the specified subset directly. For linear constraints on weights, maximize each competitor difference by LP, retaining all relevant observation and model coordinates. Uncertainty over a smooth parametric family requires its own optimization.

For benefit per resource unit multiply each row by expected volume divided by cost before forming differences, preserving the linear column. A mixture under a fraction of *blocks* is linear in total benefit, or in normalized reward at equal denominators. At unequal costs use fractions of resource and convert to block weights proportional to resource fraction divided by cost. Budget constraints can couple the weights.

For simultaneous errors $e_a$ in sup norm, an upper bound for action $a$ is the maximum of zero and $\widehat Y_b(k)-\widehat Y_a(k)+e_b+e_a$ over $b\ne a,k$. Subtract the error terms for a lower bound. There is no error term for self-comparison. These extrema are tight for unconstrained independent boxes. Shape or dependence information can improve them. Uniform error $\epsilon$ bounds regret error by $2\epsilon$ and the excess regret of empirical selection by $4\epsilon$ by applying the bound twice. The squared error of a typical rank alone does not justify this result.

## T2. When mixing helps

Minimize $z$ over $\pi$ on the action simplex with $\pi^T C\le z{\bf 1}^T$. The dual maximizes $\min_a(Cq)_a$ over distributions on thresholds. A dual distribution is a lower-bound certificate for every schedule. A pure optimum of value $r$ is unimprovable by mixing iff there is a distribution on its worst columns for which every row has expected cost at least $r$. Necessity follows by complementary slackness, sufficiency by averaging. Zero mixture regret requires every supported row to be universally optimal. For a two-row game with pure regrets $u,v>0$, mixing the first with probability $v/(u+v)$ gives $uv/(u+v)$, since each regret column has a zero entry.

The adversary knows the distribution but must fix the response before the draw. A different draw-dependent adversary obtains $\sum_a\pi_a R_a$. Rounding $B\pi$ by largest remainders changes any mean normalized portfolio loss by at most $\|\hat\pi-\pi\|_1/2\le |\mathrm{supp}(\pi)|/(2B)$. Deduct actual switching costs if relevant. Persistent queue state or altered future arrivals can destroy the convex-combination interpretation.

## T3. Simultaneous signs

Every response vanishing at zero on finite support has the same telescoping decomposition, now allowing signed weights and a terminal slope. A desirable gain is a linear functional of the schedule change. Reverse the sign of an adverse gain. For multiple candidate responses stack all gains into rows $G_a$. The largest guaranteed margin is $\max_\pi\min_j(\pi^TG)_j$, strictly positive iff no nonnegative unit-sum weighting of goals gives all actions a nonpositive sum (LP duality). A shared response in both classes precludes strict joint improvement. Equal-mass linear reward does too. Mixing can help, e.g. gains $(2,-1),(-1,2)$ average to $(1/2,1/2)$. A one-contact exchange from a larger tie to a smaller one gains the smaller tie's next slope minus the larger tie's last slope. Under unrestricted fixed volume and a fixed partner roster, iterating gives the balanced integer solution for all concave objectives.

For independent successes use a binomial tail for same-partner thresholds. For distinct successful partners multiply the generating polynomials $1-q_i+q_i z$ with $q_i=1-(1-p)^{c_i}$ within each ego. This statistic generally cannot be recovered from pooled rank counts. Temporal propagation also needs event order.

## T4. Receiver capacity

A receiver's increment from slot $k-1$ to $k$ is the number of windows with at least $k$ offers. The normalized increment is $L(k-1)-L(k)$, using $L(0)=1$. The marginal returns decrease. With one required slot per receiver, identical incremental costs and a pooled target, sort additional returns in decreasing order with earlier slots first on ties. The top $r$ increments are feasible by precedence and no other $r$ increments can admit more. Stop at the first feasible prefix. Add fixed schedule costs before comparing schedules. Differently priced increments need an integer program or dynamic program. This arithmetic makes no delay or joule claim.

## T5. One unknown outcome shared by all decisions

Let $\Theta$ be a compact polytope of weights. Measurement $q$ gives $y$ within $\delta$ of $a_q^Tw$. A policy sees $y$ and chooses one action. Its worst residual optimum is

$$\max_{y:\Theta_y\ne\varnothing}\min_i\max_{b,w\in\Theta_y}(Y_b-Y_i)w.$$

For each action $i$, choose one witness $b_i$ and a separate $w_i\in\Theta$. With **one common** $y$, impose $|a_q^Tw_i-y|\le\delta$ and $(Y_{b_i}-Y_i)w_i\ge t$ for every action. Maximize $t$, then maximize across competitor tuples. For fixed $y$, compactness supplies a maximizing witness for each action simultaneously. Conversely any feasible witnesses lower-bound each action's residual worst loss at that outcome. This proves equality. Allow self as a competitor or take the maximum with zero. Using independent outcomes would erase information value. Complexity is exponential in the number of actions. The small continuous example uses this LP. The larger experiment uses a finite bank, where every child set is constant between consecutive interval endpoints. Include the endpoints themselves for worst-case guarantees. Bayesian information uses interval lengths under uniform bounded noise. The certificate remains valid at any adaptive stopping time provided the hidden curve is in the bank and the deterministic bound holds on every observation.

## Strict-time reach

Hold all infection probabilities at the start of a timestamp. For a seed $s$, direct infection probability $u_j$ updates by $p(1-u_j)$ on every seed contact. The probability of reaching $\ell$ through $j$ updates by $p(u_j-T_{j\ell})$ on each subsequent contact, including repeated contacts in the same batch with the same old $u_j$. The events for distinct intermediaries to a fixed target depend on disjoint edge trials. Multiply failure probabilities, including direct failure, to obtain exact two-hop reach.

For a certified upper bound $U_\ell$, expose incoming edges in a batch one at a time. The new probability is at most $x+p\min(U_j^{\rm old},1-x)$ when $x$ is the previous upper bound, by a union bound and monotonicity in $x$. Initialize only the seed at one. The receiver may accumulate several successes in one batch but cannot forward them until a later batch. This supports known heterogeneous probabilities. Under interval uncertainty use lower probabilities for the lower bound and upper probabilities for the upper bound by the same uniform-random coupling. For each joint scenario use

$$[\max(0,\max_b N_2^b-H_a),\ \max(0,\max_{b\ne a}H_b-N_2^a)].$$

Then maximize endpoints over scenarios for worst-case regret. Positive lower bounds safely prune. No such claim is made for recovery, multi-hit thresholds or the cavity approximation.
