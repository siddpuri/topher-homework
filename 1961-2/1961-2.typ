#show math.equation.where(block: false): it => box(it)
#set math.vec(delim: "[")
#set math.mat(delim: "[")
#let iff = $arrow.l.r.double$
#let implies = $arrow.r.double$
#let ket(x) = $lr(| #x angle.r)$
#let state(v) = $bold(upright(#v))$

== 1(a)

Let $A$ be a countable set. Then $A$ can be enumerated by a sequence ${x_j}_(j >= 1)$.

Let $epsilon > 0$. Then let $
  epsilon_j &= epsilon / 2^(j+3) \
  a_j &= x_j - epsilon_j \
  b_j &= x_j + epsilon_j $

Each element $x_j in A$ is contained in $(a_j, b_j)$, so $A subset.eq union_(j >= 1) (a_j, b_j)$.

Meanwhile, $
  sum_(j >= 1) (b_j - a_j) &= sum_(j >= 1) 2 epsilon_j \
  &= sum_(j >= 1) epsilon / 2^(j+2) \
  &= epsilon / 2 \
  &< epsilon $

Thus $A$ has measure zero.

$qed$

== 1(b)

Let $A_k subset RR$ have measure zero for $k in {1, 2}$. Let $epsilon > 0$.

Then there exist sequences of intervals ${(a_j^k, b_j^k)}_(j >= 1)$ such that $A_k subset.eq union.big_(j >= 1) (a_j^k, b_j^k)$ and $sum_(j >= 1) (b_j^k - a_j^k) < epsilon / 2$.

Let $
  (a'_j, b'_j) = cases(
    (a_(j/2)^1, b_(j/2)^1) &"if" j "is even",
    (a_((j + 1)/2)^2, b_((j + 1)/2)^2) &"otherwise") $

Then $
  A_1 union A_2
  &subset.eq union.big_(j >= 1) (a_j^1, b_j^1) union union.big_(j >= 1) (a_j^2, b_j^2) \
  &= union.big_(j >= 1) (a'_j, b'_j) $

and $
  sum_(j >= 1) (b'_j - a'_j) &= sum_(j >= 1) (b_(j/2)^1 - a_(j/2)^1) + sum_(j >= 1) (b_((j + 1)/2)^2 - a_((j + 1)/2)^2) \
  &< epsilon / 2 + epsilon / 2 \
  &= epsilon
$

Thus $A_1 union A_2$ has measure zero.

$qed$

== 1(c)
=== (i)

Since $g$ is Riemann integrable, it is continuous a.e. by the Lebesgue Theorem. So its set of discontinuities $A_1$ has measure zero. Further, $g > 0$ a.e., so $A_2 = {x in [a, b] | g(x) = 0}$ has measure zero. This means $g$ is continuous and positive on all but $A = A_1 union A_2$, which also has measure zero by part (b).

Thus there is some sequence of intervals ${(a_i, b_i)}_(j >= 1)$ such that $A subset.eq union.big_(j >= 1) (a_i, b_i)$ and $sum_(j >= 1) (b_i - a_i) < (b - a) / 2$. So $union.big_(j >= 1) (a_i, b_i)$ cannot cover all of $(a, b)$.

Let $
  x_0 in (a, b) without union.big_(j >= 1) (a_i, b_i) eq.not emptyset. $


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

=== (ii)

If $f$ is continuous and $g$ is continuous a.e., then $f g$ must be continuous a.e., so it is also Riemann integrable by the Lebesgue Theorem.

Since $f g$ is integrable and $integral_a^b g(x) dif x > 0$, there is some $r in RR$ such that $
  r = (integral_a^b f(x) g(x) dif x) / (integral_a^b g(x) dif x). $

We need to show that $r = f(p)$ for some $p in [a, b]$. Assume that it is not. Then either $f(p) < r$ for all $p in [a, b]$ or $f(p) > r$ for all $p in [a, b]$. Assume w.l.o.g. that $f(p) < r$ for all $p in [a, b]$. Then $
  integral_a^b f(x) g(x) dif x
  &< integral_a^b r g(x) dif x \
  &= r integral_a^b g(x) dif x \
  &= integral_a^b f(x) g(x) dif x
$
which is a contradiction.

$qed$

== 1(d)
=== (i)

To show that $h$ is continuous at each irrational number in $[0, 1]$, we need to show $
  (forall x in [0, 1] without QQ).(forall epsilon > 0). (exists delta > 0). (forall y in [0, 1]).
  abs(x - y) < delta arrow.r.double abs(h(x) - h(y)) < epsilon. $

Let $x_0 in [0, 1] without QQ$ and $epsilon > 0$. Let $Q = {p/q in [0, 1] | p, q in NN, q <= 1/epsilon}$.

Note that $Q$ is finite and that $h(x) < epsilon$ for all $x in [0, 1] without Q$.

So setting $
  delta = min_{x in Q} abs(x_0 - x) $
gives us our desired property.

$qed$

=== (ii)

By the Lebesgue Theorem and the fact that $QQ$ is countable.

=== (iii)

$
  H(x) = integral_0^x h(t) dif t = lim_(n -> infinity) sum_(j = 1)^n h(j/n x) / n
$

If $x in RR without QQ$, then $h(j/n x) = 0$ for all $j in NN$, so $H(x) = 0$.

Assume on the other hand that $x = QQ$. We want to show that the limit still converges to $0$. Given any $epsilon > 0$, choose $q = ceil.l 2/epsilon ceil.r$. Note that the number of points at which $h$ is larger than $1/q$ is $
  sum_(j = 1)^(q - 1) j = (q (q - 1)) / 2 < q^2/2,
$
and even at these points $h$ is at most $1$. So for any $n > q^3/2$, $
  sum_(j = 1)^n h(j/n x) / n
  &<= (q^2/2 times 1/n) + (n times (1/q)/n) \
  &= q^2/(2n) + 1/q \
  &< q^2/q^3 + 1/q \
  &= 2/q \
  &< epsilon
$

$qed$

=== (iv)

Since $H'(x) = 0$ and $h(x)$ is not zero for all $x$, $H' eq.not h$. This does not contradict the Fundamental Theorem of Calculus, since $h$ is not continuous.

== 2(a)

Let $H(x) = integral g(x) dif x$. The extrema of $H$ occur where $H'(x) = g(x) = 0$. Since $e^x$ is positive everywhere, $g(x) = 0$ iff $sin x = 0$, that is, $x = k pi$ for $k in ZZ$. The maxima occur where $g(x)$ is decreasing, that is, for odd $k$, and the minima occur where $g(x)$ is increasing, that is, for even $k$.

== 2(b)

$
  g(t) &= e^(sin t) sin t \
  g'(t) &= e^(sin t) cos t sin t + e^(sin t) cos t \
  &= e^(sin t) cos t (sin t + 1) \
  g''(t) &= e^(sin t) cos^2 t (sin t + 1) + e^(sin t) (-sin t (sin t + 1) + cos^2 t) \
  &= e^(sin t) (sin t cos^2 t + cos^2 t - sin^2 t - sin t + cos^2 t) \
  &= e^(sin t) (2 cos^2 t + sin t (cos^2 t - sin t - 1)) \
  T_2(t) &= sum_(k=0)^2 g^(k)(0) t^k / k! = t + t^2
$

== 2(c)

$g(t) = t + t^2 + R_1(t)t^3$ for some residual series $R_1(t)$. So $
  H(x) = x^2/2 + x^3/3 + R_2(x)x^4
$ for some residual series $R_2(x)$, and $
  G(x) &= H(x^2) = x^4/2 + x^6/3 + R_2(x^2)x^8 \
  P_6(x) &= x^4/2 + x^6/3
$

== 2(d)

$
  sin(t) &= sum_(k=0)^infinity (-1)^k t^(2k + 1) / (2k + 1)! \
  &= t + R_3(t) t^3
$
for some residual series $R_3(t)$. So $sin(t^3) = t^3 + R_3(t^3) t^9$, and $
  integral_0^x sin(t^3) dif t
  &= x^4/4 + R_4(x) x^(10)
$
for some residual series $R_4(x)$.

So $
  G(x) - 2 integral_0^x sin(t^3) dif t
  &= x^4/2 + x^6/3 + R_2(x^2)x^8 - 2 (x^4/4 + R_4(x) x^(10)) \
  &= 1/3 x^6 + R_5(x) x^8
$
for some residual series $R_5(x)$, and $
  lim_(x -> 0) (G(x) - 2 integral_0^x sin(t^3) dif t) / x^6 = 1/3
$

== 3(a)

Note that $
  (A^T B)_(i j) &= sum_(k = 1)^n A_(k i) B_(k j) \
  A dot B
  &= tr(A^T B)
  = sum_(i = 1)^n (A^T B)_(i i)
  = sum_(i = 1)^n sum_(j = 1)^n A_(i j) B_(i j)
$

=== (i)

$
  A dot B
  = sum_(i = 1)^n sum_(j = 1)^n A_(i j) B_(i j)
  = sum_(i = 1)^n sum_(j = 1)^n B_(i j) A_(i j)
  = B dot A
$

=== (ii)

$
  A dot (B + C)
  &= sum_(i = 1)^n sum_(j = 1)^n A_(i j) (B_(i j) + C_(i j)) \
  &= sum_(i = 1)^n sum_(j = 1)^n A_(i j) B_(i j) + sum_(i = 1)^n sum_(j = 1)^n A_(i j) C_(i j) \
  &= A dot B + A dot C
$

=== (iii)

$
  (k A) dot B
  &= sum_(i = 1)^n sum_(j = 1)^n (k A)_(i j) B_(i j) \
  &= k sum_(i = 1)^n sum_(j = 1)^n A_(i j) B_(i j) \
  &= k (A dot B)
$

=== (iv)

$
  A dot A
  &= sum_(i = 1)^n sum_(j = 1)^n A_(i j) A_(i j) \
  &= sum_(i = 1)^n sum_(j = 1)^n A_(i j)^2 \
  &>= 0
$

$
  A dot A = 0
  &iff (forall i, j in {1, ..., n}). A_(i j)^2 = 0 \
  &iff (forall i, j in {1, ..., n}). A_(i j) = 0 \
  &iff A = 0
$

== 3(b)

A matrix $A$ is symmetric if $A^T = A$ and skew-symmetric if $A^T = -A$.

Let $A = A_s + A_k in MM_n (RR)$ where $A_s$ is symmetric and $A_k$ is skew-symmetric.

Then $
  A_(i j) &= A_s_(i j) + A_k_(i j) \
  A_(j i) &= A_s_(j i) + A_k_(j i) \
  &= A_s_(i j) - A_k_(i j) \
  A_s_(i j) &= (A_(i j) + A_(j i)) / 2 \
  A_k_(i j) &= (A_(i j) - A_(j i)) / 2 \
  A_s &= (A + A^T) / 2 \
  A_k &= (A - A^T) / 2
$

$qed$

== 3(c)

Note that $tr A^T = tr A$ by the definition of trace, so $
  A^T dot A^T
  &= tr(A A^T) \
  &= tr((A A^T)^T) \
  &= tr(A^T A) \
  &= A dot A
$ and so $
  A_s dot A_k
  &= (A + A^T)/2 dot (A - A^T)/2 \
  &= 1/4 (A + A^T) dot (A - A^T) \
  &= 1/4 (A dot A - A dot A^T + A^T dot A - A^T dot A^T) \
  &= 1/4 ((A dot A - A dot A) + (A^T dot A - A^T dot A)) \
  &= 0
$
Then $
||A||^2
  &= A dot A \
  &= (A_s + A_k) dot (A_s + A_k) \
  &= A_s dot A_s + A_s dot A_k + A_k dot A_s + A_k dot A_k \
  &= ||A_s||^2 + ||A_k||^2 + 2 (A_s dot A_k) \
  &= ||A_s||^2 + ||A_k||^2
$
 $qed$

== 4(a)

For $T: RR^n arrow.r RR^n$, $
  E_lambda (A_T) = {v in RR^n | T v = lambda v}
$

For any $v in E_lambda (A_T)$ we have $T v in E_lambda (A_T)$ because$
  T(T v) = T(lambda v) = lambda (T v).
$

$qed$

== 4(b)

Let $
  S = {vec(a, 0, b) in RR^3 mid(|) a, b in RR}
$

Then for $s = [a, 0, b]^T in S$, we have $
  T(s) = vec(4a - b, 0, 2a + b) in S
$

However $S$ is not an eigenspace of $A_T$ because $
  T(vec(1, 0, 0)) = vec(4, 0, 2) eq.not lambda vec(1, 0, 0)
$

== 5(a)

For $k = 1, 2,$ let $ket(psi_k) = alpha_k ket(0) + beta_k ket(1)$ with $alpha_k, beta_k in CC$ and $|alpha_k|^2 + |beta_k|^2 = 1$. Then $
  ket(psi_1) times.o ket(psi_2)
  &= (alpha_1 ket(0) + beta_1 ket(1)) times.o ket(psi_2) \
  &= alpha_1 (ket(0) times.o ket(psi_2)) + beta_1 (ket(1) times.o ket(psi_2)) \
  &= alpha_1 (ket(0) times.o (alpha_2 ket(0) + beta_2 ket(1))) + beta_1 (ket(1) times.o (alpha_2 ket(0) + beta_2 ket(1))) \
  &= alpha_1 alpha_2 ket(00) + alpha_1 beta_2 ket(01) + beta_1 alpha_2 ket(10) + beta_1 beta_2 ket(11)
$

Let state $S = a_(00) ket(00) + a_(01) ket(01) + a_(10) ket(10) + a_(11) ket(11)$ with $a_(00), a_(01), a_(10), a_(11) in CC$ and $|a_(00)|^2 + |a_(01)|^2 + |a_(10)|^2 + |a_(11)|^2 = 1$.

Then if $S$ is separable, $
  & S = ket(psi_1) times.o ket(psi_2) \
  iff& a_(00) ket(00) + a_(01) ket(01) + a_(10) ket(10) + a_(11) ket(11) = ket(psi_1) times.o ket(psi_2) \
  iff& (a_(00), a_(01), a_(10), a_(11)) = (alpha_1 alpha_2, alpha_1 beta_2, beta_1 alpha_2, beta_1 beta_2) \
  implies& a_(00) a_(11) = alpha_1 alpha_2 beta_1 beta_2 = a_(01) a_(10)
$

It remains to show that if $a_(00) a_(11) = a_(01) a_(10)$, then $S$ is separable. Let $a_(00), a_(01), a_(10), a_(11) in CC$ with $|a_(00)|^2 + |a_(01)|^2 + |a_(10)|^2 + |a_(11)|^2 = 1$ and $a_(00) a_(11) = a_(01) a_(10)$.

*Case 1:* $a_(00) = 0$.

Then $a_(01) a_(10) = 0$, so at least one of $a_(01)$ and $a_(10)$ is zero.

If $a_(01) = 0$, then choose $
  (alpha_1, beta_1, alpha_2, beta_2) = (0, 1, a_(10), a_(11))
$
If $a_(10) = 0$, then choose $
  (alpha_1, beta_1, alpha_2, beta_2) = (a_(01), a_(11), 0, 1)
$

In either case, $|alpha_1|^2 + |beta_1|^2 = 1$ and $|alpha_2|^2 + |beta_2|^2 = 1$.

*Case 2:* $a_(00) eq.not 0$.

Given the expansion of $ket(psi_1) times.o ket(psi_2)$, we have the following constraints on $alpha_1, beta_1, alpha_2, beta_2$:
$
  alpha_1 &= c \
  alpha_2 &= a_(00)/c \
  beta_2 &= a_(01)/c \
  beta_1 &= a_(10)/alpha_2 = c a_(10) / a_(00) \
  beta_1 &= a_(11)/beta_2 = c a_(11) / a_(01) = c a_(10) / a_(00)
$

So choose $
  (alpha_1, beta_1, alpha_2, beta_2) = (c, c a_(10)/a_(00), 1/c a_(00), 1/c a_(01))
$

To verify: $
  (alpha_1 ket(0) + beta_1 ket(1)) times.o (alpha_2 ket(0) + beta_2 ket(1))
  &= alpha_1 alpha_2 ket(00) + alpha_1 beta_2 ket(01) + beta_1 alpha_2 ket(10) + beta_1 beta_2 ket(11) \
  &= a_(00) ket(00) + a_(01) ket(01) + a_(10) ket(10) + (a_(10) a_(01)) / a_(00) ket(11) \
  &= a_(00) ket(00) + a_(01) ket(01) + a_(10) ket(10) + a_(11) ket(11)
$

The remaining question is whether we can choose $c in CC$ to make $|alpha_1|^2 + |beta_1|^2 = 1$ and $|alpha_2|^2 + |beta_2|^2 = 1$. For the second constraint, we get $
  |alpha_2|^2 + |beta_2|^2
  &= (|a_(00)|^2 + |a_(01)|^2) / (|c|^2) \
  implies |c|^2 &= |a_(00)|^2 + |a_(01)|^2 \
  c &= sqrt(|a_(00)|^2 + |a_(01)|^2)
$

Substituting that into the first constraint, we get $
  |alpha_1|^2 + |beta_1|^2
  &= |c|^2 + lr(|c a_(10) / a_(00)|)^2 \
  &= |c|^2 (1 + (|a_(10)|^2) / (|a_(00)|^2)) \
  &= (|a_(00)|^2 + |a_(01)|^2) (1 + (|a_(10)|^2) / (|a_(00)|^2)) \
  &= |a_(00)|^2 + |a_(01)|^2 + |a_(10)|^2 + (|a_(01)|^2 |a_(10)|^2) / (|a_(00)|^2) \
  &= |a_(00)|^2 + |a_(01)|^2 + |a_(10)|^2 + |a_(11)|^2 \
  &= 1
$

$qed$

== 5(b)

$
  ket(Phi^+)
  &= 1/sqrt(2) (ket(00) + ket(11)) \
  &= a_(00) ket(00) + a_(01) ket(01) + a_(10) ket(10) + a_(11) ket(11)
$ is not separable, since $a_(00) a_(11) = 1/2$ and $a_(01) a_(10) = 0$.

$qed$

== 5(c)

Measuring $
  state(u) = 1/sqrt(2) ket(00) + 1/2 ket(01) + 1/2 ket(10)
$
with respect to the standard basis of $CC^4$ yields $ket(00)$ with probability $1/2$, or $ket(01)$ or $ket(10)$ with probability $1/4$ each.

Measuring $
  state(u)
  &= 1/sqrt(2) ket(00) + 1/2 ket(01) + 1/2 ket(10) \
  &= 1/2 (1/sqrt(2) (ket(00) + ket(11)))
   + 1/2 (1/sqrt(2) (ket(00) - ket(11)))
   + 1/sqrt(2) (1/sqrt(2) (ket(01) + ket(10)))
$
with respect to the Bell basis yields $ket(Psi^+)$ with probability $1/2$, or $ket(Phi^+)$ or $ket( Phi^- )$ with probability $1/4$ each.

== 5(d)
=== (i)

$
  (I_2 times.o I_2) ket(00)
  &= mat(1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1)
  & vec(1, 0, 0, 0)
  &= vec(1, 0, 0, 0) \
  (X times.o I_2) ket(00)
  &= mat(0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0)
  & vec(1, 0, 0, 0)
  &= vec(0, 0, 1, 0) \
  (Z times.o I_2) ket(00)
  &= mat(1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1)
  & vec(1, 0, 0, 0)
  &= vec(1, 0, 0, 0) \
  (X Z times.o I_2) ket(00)
  &= mat(0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0)
  & vec(1, 0, 0, 0)
  &= vec(0, 0, 1, 0)
$

=== (ii)

$
  sqrt(2) thick ket(Phi^+)
  &= ket(00) + ket(11) =
  && vec(1, 0, 0, 1) \
  sqrt(2) thick (I_2 times.o I_2) ket(Phi^+)
  &= mat(1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1)
  && vec(1, 0, 0, 1)
  &&= vec(1, 0, 0, 1) \
  sqrt(2) thick(X times.o I_2) ket(Phi^+)
  &= mat(0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0)
  && vec(1, 0, 0, 1)
  &&= vec(0, 1, 1, 0) \
  sqrt(2) thick (Z times.o I_2) ket(Phi^+)
  &= mat(1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1)
  && vec(1, 0, 0, 1)
  &&= vec(1, 0, 0, -1) \
  sqrt(2) thick (X Z times.o I_2) ket(Phi^+)
  &= mat(0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0)
  && vec(1, 0, 0, 1)
  &&= vec(0, -1, 1, 0)
$
