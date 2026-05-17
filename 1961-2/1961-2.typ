#show math.equation.where(block: false): it => box(it)
#let ifthenelse(cond, a, b) = $cases(#a "if" #cond, #b "otherwise")$

== 1(a)

Let $A$ be a countable set. Then $A$ can be enumerated by a sequence ${x_i}_(i >= 1)$.

Let $epsilon > 0$. Then let $
  epsilon_i &= epsilon / 2^(i+3) \
  a_i &= x_i - epsilon_i \
  b_i &= x_i + epsilon_i $

Each element $x_i in A$ is contained in $(a_i, b_i)$, so $A subset.eq union_(i >= 1) (a_i, b_i)$.

Meanwhile, $
  sum_(i >= 1) (b_i - a_i) &= sum_(i >= 1) 2 epsilon_i \
  &= sum_(i >= 1) epsilon / 2^(i+2) \
  &= epsilon / 2 \
  &< epsilon $

Thus $A$ has measure zero.

$qed$

== 1(b)

Let $A_k subset RR$ have measure zero for $k in {1, 2}$. Let $epsilon > 0$.

Then there exist sequences of intervals ${(a_i^k, b_i^k)}_(i >= 1)$ such that $A_k subset.eq union.big_(i >= 1) (a_i^k, b_i^k)$ and $sum_(i >= 1) (b_i^k - a_i^k) < epsilon / 2$.

Let $
  (a'_i, b'_i) = cases(
    (a_(i/2)^1, b_(i/2)^1) &"if" i "is even",
    (a_((i + 1)/2)^2, b_((i + 1)/2)^2) &"otherwise") $

Then $
  A_1 union A_2
  &subset.eq union.big_(i >= 1) (a_i^1, b_i^1) union union.big_(i >= 1) (a_i^2, b_i^2) \
  &= union.big_(i >= 1) (a'_i, b'_i) $

and $
  sum_(i >= 1) (b'_i - a'_i) &= sum_(i >= 1) (b_(i/2)^1 - a_(i/2)^1) + sum_(i >= 1) (b_((i + 1)/2)^2 - a_((i + 1)/2)^2) \
  &< epsilon / 2 + epsilon / 2 \
  &= epsilon
$

Thus $A_1 union A_2$ has measure zero.

$qed$

== 1(c)

Since $g$ is Riemann integrable, it is continuous a.e. by the Lebesgue Theorem. So its set of discontinuities $A_1$ has measure zero. Further, $g > 0$ a.e., so $A_2 = {x in [a, b] | g(x) = 0}$ has measure zero. This means $g$ is continuous and positive on all but $A = A_1 union A_2$, which also has measure zero by part (b).

Thus there is some sequence of intervals ${(a_i, b_i)}_(i >= 1)$ such that $A subset.eq union.big_(i >= 1) (a_i, b_i)$ and $sum_(i >= 1) (b_i - a_i) < (b - a) / 2$. So $union.big_(i >= 1) (a_i, b_i)$ cannot cover all of $(a, b)$.

Let $
  x_0 in (a, b) without union.big_(i >= 1) (a_i, b_i) eq.not emptyset. $


Note that $g$ is continuous and positive at $x_0$, so $
  (exists epsilon' > 0). (forall x in (a, b)).
  abs(x - x_0) < epsilon' arrow.r.double abs(g(x) - g(x_0)) < g(x_0) / 2. $

To avoid edge collisions, choose $epsilon$ to be the smallest value of $epsilon'$, $x_0 - a$, and $b - x_0$. Then $(x_0 - epsilon, x_0 + epsilon) subset (a, b)$, and $g(x) > g(x_0) / 2$ for all $x in (x_0 - epsilon, x_0 + epsilon)$.

Then $
  integral_a^b g(x) dif x
  &= integral_a^(x_0 - epsilon) g(x) dif x
    + integral_(x_0 - epsilon)^(x_0 + epsilon) g(x) dif x
    + integral_(x_0 + epsilon)^b g(x) dif x \
  &>= 0 + integral_(x_0 - epsilon)^(x_0 + epsilon) g(x) dif x + 0 \
  &>= 2 epsilon g(x_0) / 2 \
  &> 0
$

$qed$

== 1(d)
=== (i)

To show that $h$ is continuous at each irrational number in $[0, 1]$, we need to show $
  (forall x in [0, 1] without QQ).(forall epsilon > 0). (exists delta > 0). (forall y in [0, 1]).
  abs(x - y) < delta arrow.r.double abs(h(x) - h(y)) < epsilon. $

Let $x_0 in [0, 1] without QQ$ and $epsilon > 0$. Let $Q = {p/q in [0, 1] | q <= floor.l 1/epsilon floor.r}$. Note that $Q$ is finite and that $h(x) < epsilon$ for all $x in [0, 1] without Q$. So setting $
  delta = min_{x in Q} abs(x_0 - x) $
gives us our desired property.

=== (ii)
By the Lebesgue Theorem and the fact that $QQ$ is countable.
