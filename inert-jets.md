---
title: "An integral test for absolute shtuki"
subtitle: "Frobenius and the jets of a CM theta section at an inert prime"
date: "12 December 2026"
lang: en
---

**A positive result and a limitation.** The Frobenius translates of the kernel of Fontaine's map give exactly the real-valued positive part in the prime sum. On the actual theta lattice, the first step gives the correct whole number of factors of $p$ for an isolated pair. With several pairs one must impose a shared constraint at every embedding. At $p=3$ the independent terms can all be zero while **every jet of the specified order is divisible by 9**.

This is a follow-up to the [first note](absolute-shtuki.md). The local comparison, the proposed formula below and the tests build on the linked inputs from the [Lean source][guide] at revision `d2b019f`. The [verification note](verification.md) gives a second proof of the first-range formula and a counterexample at the cutoff. [CMImage.image](CMImage.lean) now proves the local first-range formula in Lean via the [direct all-variable argument](lattice-audit.md#a-direct-proof-in-all-variables). This project has not rebuilt the RH proof. The calculation gives a condition on a proposed absolute shtuka. It leaves the global construction open.

## 1. The two predictions

Write $\mathcal O=\mathcal O_{\mathbb C_p}$ and normalize $v(p)=1$. Take an odd inert prime $p$ in the CM setting of the proof. Write $P$ for the permutation of places given by multiplication by $-p$ on the cyclotomic labels, leaving any row index unchanged. The [partner rule][partners] at positive odd $e$ is $P^e$. For nonnegative integer orders $\nu_i$ write

$$
S(\nu)=\sum_i\sum_{e\ge 1,\ e\ \mathrm{odd}}
   [\,\nu_i/p^e-\nu_{P^e i}\,]_+,\qquad [x]_+=\max(0,x).
$$

This uses the kernel of [`localPrimeSumTotal`][sum] with test orders. The global theorem chooses particular weights. We will vary the orders freely.

**What the jet measures.** Use the translated theta section $\vartheta(0)=1$, the integral formal parameter $h$ at the translated origin, and integral linear forms $L_r$ with multiplicities $m_r$. Define

$$
\Theta(z)=\prod_r\vartheta(L_r(z))^{m_r},\qquad
\mathcal L=\Theta\,\mathcal O[[h(L_r):r]] .
$$

The second factor means the image of all integral series in independent parameters. Truncation in the variables $z_i$ gives finite modules of jets, filtered by order and by powers of $p$. In the fraction field take the image ideal

$$
\mathfrak J_\nu=\{(\partial^\nu F)(0):F\in\mathcal L\},
\qquad j_p(\nu)=\min_{0\ne t\in\mathfrak J_\nu}v(t).
$$

Here $\partial^\nu$ uses ordinary derivatives, so the coefficient is multiplied by $\nu!=\prod_i\nu_i!$. Only finitely many parameter monomials affect each jet. The construction uses the curve, section and forms before introducing any prime-sum estimate.

**Exact formula in the first range.** Assume the integral forms have an integral left inverse and satisfy

$$
\sum_r m_r L_r^{p+1}\equiv U\Gamma_1\pmod{p\mathcal O},
\qquad \Gamma_e=\sum_i z_i^{p^e}z_{P^e i},\quad U\in\mathcal O^\times .
$$

These properties hold with $U=1$ for an integral [resolution of the identity][resolution] by the [coupling congruence][frame] at an inert prime. We allow a common unit to accommodate a change of coordinates. Use the CM hypotheses detailed in Section 3 below. If every $\nu_i<p^2$, then

$$
\boxed{\displaystyle j_p(\nu)=\sum_i\lfloor\nu_i/p\rfloor-M(\nu)}
$$

where $M$ is the maximum of $\sum_i n_i$ over nonnegative integers satisfying

$$
p n_i+n_{P^{-1}i}\le \nu_i\quad\text{for every }i.
$$

A copy of $z_i^p z_{Pi}$ uses $p$ derivatives at the source and one at the destination. An order used by an incoming term is unavailable to an outgoing term. There is **no restriction on the total degree** in this formula.

### Three consequences

* **Isolated pair.** For distinct $i,Pi$ take orders $y<p^2$ and $w<p$ there and zero elsewhere. Only $n_i$ can be positive. Thus $j_p=[\lfloor y/p\rfloor-w]_+=\lfloor[y/p-w]_+\rfloor$. For $d=9239$, $p=23$, $y=100$, $w=3$ from the first note, the first comparison has degree $31/23$ and the jet ideal is $23\mathcal O$. This concerns the first term. A sum over further iterates or other starting places is a different quantity.
* **Four competing pairs.** On a four-cycle, set every order to $p$. Each $n_i$ is 0 or 1 and adjacent ones are impossible. Two opposite ones are feasible. Hence $M=2$, $j_p=4-2=2$, while $S=0$. Increasing every order to $p+1$ permits four ones and gives $j_p=0$ with the same $S$. The prime sum alone cannot distinguish these two jet ideals.
* **Several copies.** In [Lean's `LeastValLE`][least], one minimizes the sum of coefficient valuations over splittings $\nu=\sum_c\alpha_c$. In this range the minimum for one coefficient of degree $\alpha$ is $-M(\alpha)$. Adding any feasible choices for the separate copies gives a feasible choice for $\nu$. Putting the entire order into one copy attains $-M(\nu)$, since the other constant terms can be 1. Thus for any positive number of copies, including twelve, adding $v(\nu!)$ **once** gives the same $j_p(\nu)$.

## 2. The comparison over the period ring

Let $A=A_{\mathrm{inf}}=W(\mathcal O_{\mathbb C_p^\flat})$ with Witt Frobenius $\varphi$, [surjection][onto] $\theta:A\to\mathcal O$ and [kernel][xi] $I=(\xi)$. Here $\theta$ denotes Fontaine's map and $\vartheta$ denotes the theta section. For compatible primitive roots of unity use the [cyclotomic generator][xisum]

$$
\xi=\sum_{k=0}^{p-1}[\epsilon^{1/p}]^k .
$$

The [arithmetic derivative][prism] $\delta(x)=(\varphi(x)-x^p)/p$ gives a decreasing filtration on the target. For $w,y\ge0$ integers and $e\ge1$ put

$$
D_w=\theta(\delta(I^{w+1})),\qquad
B_e(y)=\theta(\varphi^{-e}(I^y)).
$$

Both are ideals. Indeed $\theta\varphi(\xi)=p$, so
$\theta\delta(a\xi^{w+1})=p^w\theta\varphi(a)$ and $D_w=p^w\mathcal O$ by surjectivity. In particular $\theta\delta(\xi)=1$ even though $\theta(\xi)=0$. The derivative needs the lift to $A$.

In the opposite direction $B_e(y)=(\eta_e^y)$ with

$$
\eta_e=\theta\varphi^{-e}(\xi)
=\frac{\zeta_{p^e}-1}{\zeta_{p^{e+1}}-1},\qquad v(\eta_e)=p^{-e}.
$$

The valuation follows from $v(\zeta_{p^r}-1)=1/(p^{r-1}(p-1))$, since all primitive conjugates give the same valuation and the cyclotomic polynomial takes the value $p$ at 1. Consequently

$$
\deg\operatorname{im}\big(D_w\longrightarrow\mathcal O/B_e(y)\big)
=[y/p^e-w]_+ .
$$

Here degree means the valuation of the zeroth Fitting ideal. The image is cyclic with relation ideal $(B_e(y):D_w)$, which proves the formula even when the image vanishes. Ordinary composition length over this nondiscrete valuation ring would be inappropriate. Summing over the odd iterates selected by the CM orientation recovers $S$. Replacing $I$ by $(p)$ would give $v(\theta\varphi^{-e}(p))=1$ for every $e$ and lose the decay. This distinguishes the two models from the first note.

### A comparison of ideals

There is a way to impose the shared constraint directly with these ideals. After reserving $n_{P^{-1}i}\le\nu_i$ derivatives for the incoming term, require

$$
B_1(\nu_i-n_{P^{-1}i})\subseteq D_{n_i}
\quad\text{for every } i.
$$

By valuation this is exactly the constraint in Section 1. In the first range the result is the identity of fractional ideals

$$
\mathfrak J_\nu=\nu!\sum_{n\ \mathrm{admissible}}\prod_i D_{n_i}^{-1}.
$$

The sum is finite. The following proof computes its left side from the theta section independently. The equality compares images in $\mathbb C_p$. It does not supply a functor from the CM formal group to a global shtuka.

## 3. Computing the image from the theta section

Here is the mathematical argument for the exact formula. The important issue is whether an integral change of variables can remove all the other terms without changing the coefficient ideal. In many variables even a term of total degree $p^2+p$ can contribute.

### 3.1. Integral coordinates and the addition identity

Use a [normalized CM lattice][CM] for a prime $d\equiv7\bmod 8$ with $p$ inert. Take $h$ to be `translatedY`, or a change of this coordinate by an integral series with unit linear coefficient. Let

$$
R=\mathcal O[z_i:i]/(z_i^{p^2}:i),\qquad R_K=R[1/p].
$$

All expansions and divisions by series with constant term 1 are first made in $R_K$. We say two units there agree up to an integral unit if their quotient is in $R^\times$.

The Lean inputs are the [integral formal group law][add], [integrality of the translated $X$-coordinate][x], and [integrality of ordinary coefficients below the prime norm][below], which is $p^2$ here. For any integral linear form $L=\sum c_i z_i$, each $h(c_i z_i)$ is integral in $R$ by the last fact. Adding the inputs by the formal group law shows that $h(L)$ is integral, even if the total degree exceeds $p^2$. The same follows for the translated $X$-coordinate $x(L)$. Since the $L_r$ have an integral left inverse and $h'(0)$ is a unit, linear combinations of the $h(L_r)$ give $z_i$ modulo degree two. Correcting successively in higher total degrees gives every $z_i$ in their algebra. Thus the parameter factor fills $R$.

By the [theta addition formula][addition] and the [sigma square identity][square],

$$
T(u,v)=\frac{\vartheta(u+v)\vartheta(u-v)}
{\vartheta(u)^2\vartheta(v)^2}=1-x(u)x(v).
$$

It is an integral unit for integral linear inputs. With $a_0=(y+z)/2$, $b_0=(y-z)/2$, division of four such identities gives

$$
\frac{\vartheta(x+y+z)\vartheta(x)\vartheta(y)\vartheta(z)}
{\vartheta(x+y)\vartheta(x+z)\vartheta(y+z)}
=\frac{T(x+a_0,a_0)T(a_0,b_0)}
{T(x+a_0,b_0)T(a_0,a_0)} .
$$

Here $x,y,z$ on the left are input forms, and 2 is invertible. This ratio is therefore an integral unit. In multiplicative terms, modulo integral units, $\vartheta(u+v)/(\vartheta(u)\vartheta(v))$ is additive in either argument. Induction expresses $\vartheta(\sum c_i z_i)$ as its one-variable factors times the pair quotients, up to an integral unit.

### 3.2. The two coefficients that can survive

Put $g=-\log\vartheta$, $D=p+1$, and let $f=-g^\flat$ be the part of $\log\vartheta$ in degrees $D\bmod(p^2-1)$. The [integral remainder lemma][flat] gives $\vartheta\exp(-f)\in\mathcal O[[h]]^\times$. Thus we may use $\exp f$ in the ratio above, with the result still an integral unit. For one or two variables only two degrees of $f$ can contribute in $R$, since $D+2(p^2-1)>2(p^2-1)$. Write

$$
f(t)=\frac{a}{p}t^D+\frac{b}{p^2}t^{pD}+\cdots .
$$

The [unit coefficient lemma][lead] gives $a\in\mathcal O^\times$. We need $b\equiv a^p\bmod p\mathcal O$, including integrality of $b$. Here is a way to extract it from the three-input ratio.

Take three independent variables. In the logarithm of the ratio for $\exp f$, inclusion and exclusion leave just the monomials involving all three. Call the degree-$D$ part $Q$. It is integral, since every contributing exponent is below $p$, and $p\mid D!$. Set $\beta=(p-1,1,1)$. The coefficient at $p\beta$ of the **ratio** is integral and is

$$
\frac{b}{p^2}\binom{pD}{p\beta}+
\frac{[z^{p\beta}]Q^p}{p!}.
$$

For any multi-index $|\beta|=D$,
$\binom{pD}{p\beta}\equiv\binom D\beta\bmod p^2$.
Indeed, expand $((\sum z_i)^p)^D$. Two mixed factors supply $p^2$, and exactly one mixed factor cannot give exponents all divisible by $p$. Here $\binom D\beta=p(p+1)$ and $[z^\beta]Q=(p+1)a$. Multiplying the displayed expression by $p$ first gives $b\in\mathcal O$ since the coefficient of $b$ is a unit. Reduction modulo $p\mathcal O$ and $(p-1)!\equiv-1\bmod p$ now give $b-a^p\equiv0$.

### 3.3. Removing the remaining denominators

Write $[\,\cdot\,]_{\le2}$ for retention of monomials using at most two variables. The pair decomposition in 3.1 shows that $\Theta$ agrees up to an integral unit with $\exp(A/p+B/p^2)$, where

$$
A=a\left[\sum_r m_rL_r^D\right]_{\le2},\qquad
B=b\left[\sum_r m_r L_r^{pD}\right]_{\le2}.
$$

Indeed, the one-variable factors supply the pure powers and each pair quotient supplies exactly the mixed powers on that pair. By the frame congruence, $V=(A-aU\Gamma_1)/p$ is integral. Denote its coefficients by $V_\beta$. The key higher-degree congruence in $R$ is

$$
B\equiv p\sum_\beta V_\beta^p z^{p\beta}\pmod{p^2 R}.
$$

To verify it, take a surviving monomial $z^\alpha$ of degree $pD$. If some $\alpha_i$ is not divisible by $p$, then $\sum_i\lfloor\alpha_i/p\rfloor\le p$ while $v((pD)!)=p+2$. Every $\alpha_i<p^2$, so the multinomial coefficient is divisible by $p^2$. Otherwise $\alpha=p\beta$ with every $\beta_i<p$. The monomial $z^\beta$ is absent from $\Gamma_1$. Writing $L_r=\sum_i c_{ri}z_i$, we have

$$
V_\beta=a\,\frac{\binom D\beta}{p}
\sum_r m_r\prod_i c_{ri}^{\beta_i}
$$

on supports of size at most two. Apply the multinomial congruence of 3.2, $b\equiv a^p$, and the Frobenius identity modulo $p\mathcal O$. The integer factors $m_r$ and $\binom D\beta/p$ are fixed by that Frobenius. This proves the claim. Terms with some $\beta_i\ge p$ vanish after multiplying the exponents by $p$.

After removing $\exp(aU\Gamma_1/p)$ the remaining exponential therefore factors as

$$
\exp(W)\prod_\beta \exp(t_\beta+t_\beta^p/p),
\qquad t_\beta=V_\beta z^\beta,
$$

with $W$ integral of degree $pD$ and supported on at most two variables per monomial. Split $\exp(W)$ into exponentials of individual monomials. Each such monomial has some exponent at least $p$, so its $p$-th power vanishes in $R$ and the surviving factorials are units. Each other factor is the [Artin–Hasse exponential][AH] at $t_\beta$ because $t_\beta^{p^2}=0$. For completeness its integrality follows by taking formal logarithms in

$$
\exp\left(\sum_{j\ge0}t^{p^j}/p^j\right)
=\prod_{p\nmid n,\ n\ge1}(1-t^n)^{-\mu(n)/n}.
$$

The exponents on the right are in $\mathbb Z_p$, so their binomial series are integral. We have proved the equality of lattices inside $R_K$

$$
\mathcal L\bmod(z_i^{p^2}:i)
=\exp(aU\Gamma_1/p)\,R .
$$

### 3.4. Reading off the minimum

A term indexed by $n$ has exponent $m(n)_i=p n_i+n_{P^{-1}i}$ and coefficient $(aU/p)^{\sum n_i}/\prod_i n_i!$. Distinct choices cannot cancel. Indeed, $p v_i=-v_{P^{-1}i}$ on a difference vector would imply $p\max|v_i|=\max|v_i|$, so $v=0$. For $m(n)\le\nu$ all $n_i<p$ and the denominator factorials are units. The smallest coefficient valuation possible after multiplying by any element of $R$ is $-M(\nu)$. A maximizing choice attains it by multiplication by $z^{\nu-m(n)}$. This multiplier is allowed after absorbing the integral unit because the parameter algebra fills $R$.

Finally, $v(\nu!)=\sum_i\lfloor\nu_i/p\rfloor$ in this range. This proves the formula and the ideal comparison of Section 2.

## 4. A bound in arbitrary degree

For this part assume the [Lean normal form][normal] with the [unit leading coefficients][normalexist] at an inert prime. In particular, for $F=\Theta H$ it says

$$
F(\varpi z)=W(z)\exp\left(c\sum_{e\ \mathrm{odd},\,j\ge0}
\lambda_{ej}\Gamma_e^{p^j}\right),
$$

where $W$ is integral, $v(\varpi)=\rho=1/(p^2-1)$, $c=\varpi^{p+1}/p$, $v(c)=-(p-2)/(p-1)$, the $\lambda_{ej}$ are integral and the $\lambda_{e0}$ are units. For $H=1$, $W(0)=1$. The exponents $e$ here and below are positive.

Replace each power of a sum by the sum of the powers. The difference is divisible by $p$, so its exponential after multiplication by $c$ is an integral unit by $v(pc)=1/(p-1)$ and $v(k!)\le k/(p-1)$. This leaves a product of factors

$$
E_e(X)=\exp\left(c\sum_{j\ge0}\lambda_{ej}X^{p^j}\right),
\qquad X=z_i^{p^e}z_{P^e i}.
$$

The coefficient of $X^m$ has valuation exactly $-d_p(m)$ with

$$
d_p(m)=\frac{p-2}{p-1}m+v(m!)
=m-\frac{s_p(m)}{p-1},
$$

where $s_p$ is digit sum in base $p$. The contribution using only $j=0$ has this valuation. Every other decomposition $\sum_j k_j p^j=m$ uses fewer than $m$ factors of $c$ and $\prod_j k_j!$ divides $m!$. Thus that lowest term is unique.

Maximize $\sum_{i,e} d_p(n_{i,e})$ over nonnegative integers subject to

$$
\sum_e p^e n_{i,e}+\sum_e n_{P^{-e}i,e}\le\nu_i
\quad\text{for all }i.
$$

Only finitely many $e$ can contribute. Call this maximum $C(\nu)$. Rescaling back gives

$$
\boxed{\displaystyle j_p(\nu)\ge v(\nu!)-\rho|\nu|-C(\nu).}
$$

If a **unique** maximizing array uses every available derivative, the section $\Theta$ itself attains equality. Its term uses the constant coefficient 1 of the integral factor and every other contribution has higher valuation. In other cases a sharper estimate may require information about that factor. For example, at $p=3$ and $(0,0,0,8)$ this bound gives 1 while the exact answer is 2.

### Relation to the estimates in Lean

By Legendre's formula and the geometric series over odd $e$, the right side equals

$$
S(\nu)-\frac{\sum_i s_p(\nu_i)}{p-1}
+\left(\sum_{i,e}\min(\nu_i/p^e,\nu_{P^e i})-C(\nu)\right).
$$

The parenthesis is nonnegative since each $d_p(n_{i,e})\le n_{i,e}$ and each $n_{i,e}$ satisfies both separate upper bounds. This refines the independent [sum of minima][near] for ordinary coordinate jets by tracking shared orders. The estimate also works for products of coefficient values on several copies with the single overall factorial, because $d_p(a+b)\ge d_p(a)+d_p(b)$.

There are three distinct issues in transferring this local calculation to the proof.

1. [`Count`][count] treats products of minors, including higher columns, with a loss depending on the shape and number of boxes. The calculation here treats individual coordinate derivatives.
2. [`Cases`][cases] and [`BoundAttained`][sharp] use selected degrees near admissible weights, twelve copies, and controlled extra factors. Arbitrary test orders on a four-cycle need not satisfy those hypotheses. The example with $S=0$ rules out unconditional equality for the local lattice. It is consistent with the stated Lean estimates.
3. At exceptional primes [`MarkOperator`][mark] bounds the colength of an image of a scaled Hecke operator. [`LocalDivisibility`][loss] allows a submodule of index dividing $p^\ell$ with $\ell\le\mathrm{allowedLoss}(p)\dim$, and reduces the guaranteed valuation by $\mathrm{allowedLoss}(p)$. Our image ideal uses the full formal parameter ring. It cannot determine that source index. Even in elementary linear algebra one can replace a source by $p^k$ times itself without changing the frame or $S$ and thereby change the index. A comparison for the global problem must also specify the source lattice and the Hecke map.

## 5. Independent test on a CM curve

Take the [CM curve of discriminant $-7$][curve]

$$
E:\ Y^2=X^3-35X-98,\qquad t=(7,0).
$$

Here the discriminant $-7$ refers to the CM order. The endomorphisms $\alpha=(1+\sqrt{-7})/2$ and $\bar\alpha$ have norm two. Their kernels are distinct since $\alpha+\bar\alpha=1$. The nonzero kernel points are conjugate, so they are the other two points of order two, whose $X$-coordinates are $(-7\pm\sqrt{-7})/2$. This makes $t$ suitable for the translated section. The primes 3 and 13 are inert. Both are prime to 112, so the homothety with $s^4=1/112$ normalizing $\wp''(t)$ from 224 to 2 changes the jet values only by units. In formulas with $\wp$, $t$ also denotes a half-period representing the point.

### Recovering the section

With $x(z)=\wp(t+z)-7$, use the invariant parameter $z$ and write $h=x'/2$ and $g=-\log\vartheta$. The equations used for the computation are

$$
x''=224+84x+6x^2,\qquad g''=8+x,\qquad h'(0)=112,
$$

with $x,x',g,g'$ zero at 0. The first follows from $\wp''=6\wp^2-70$. The coordinate $h$ differs from the normalized `translatedY` by a unit rescaling and an integral multiple of the translated $X$-coordinate of order two. It generates the same integral parameter ring. The [logarithmic derivative identity][log] determines $g''$ up to a constant.

For the constant, the reduced sigma function has $-(\log\sigma)''=\wp+C$ by its [lattice transformation law][sigma] and principal part. The pullback $\sigma(\alpha z)$ has zeros at the origin and the nonzero kernel point $r$ modulo the lattice. Divide it by $\sigma(z)\sigma(z-r)$. The quotient extends without zeros or poles and has constant multipliers under lattice shifts, since the terms linear in $z$ in the transformation rules cancel by $\alpha\bar\alpha=2$. Its logarithmic derivative is entire and elliptic, hence constant. Comparing second logarithmic derivatives at zero gives $(\alpha^2-2)C=X(r)$. Adding the conjugate-endomorphism equation gives $-7C=-7$. Thus $C=1$ and $g''(0)=7+1=8$. Twisted translation changes the logarithm of the shifted sigma by an affine term.

### Computing the lattice directly

Take the four labels $(1,2,4,3)$ modulo 5, in cycle order under multiplication by $-p$ for both primes. With $\zeta$ a primitive fifth root, put

$$
L_r=\sum_{i\in\{1,2,4,3\}}\zeta^{ri}z_i,\quad
0\le r<5,\qquad m_r=5.
$$

The Fourier inverse supplies the integral left inverse. Dividing the forms by 5 gives a resolution of the identity, so using $L_r$ amounts to scaling the variables by the unit 5. This is a small local example. It does not instantiate the global size conditions.

To verify the hypothesis of Section 4 directly, for every odd $e$ orthogonality gives $\sum_r5L_r^{p^e+1}\equiv25\Gamma_e\bmod p$. Indeed only pairs $p^e i+j\equiv0\bmod5$ survive. Apply the [one-variable expansion][expansion] to each form. Raising the congruence to $p^j$ and reducing modulo $p$ gives the required sum for each $j$, since $5^{p^j}\equiv5$. The factor $25$ and the change of scale from the homothety are units and can be absorbed in the $\lambda_{ej}$. The error exponentiates to an integral unit as in Section 4, and the [scaled parameter][scaled] is integral. This supplies the normal form locally without assuming that these labels occur as a full global level.

Set $b_j=\frac15\sum_r\zeta^{-rj}h(L_r)$ for $0\le j<5$. These generate the same parameter algebra. For $N=|\nu|$ and $w=\sum_i i\nu_i\bmod5$ the derivatives are integers,

$$
\partial^\nu b_j(0)=\mathbf1_{w=j}\,h^{(N)}(0),\qquad
\partial^\nu\log\Theta(0)=-25\mathbf1_{w=0}\,g^{(N)}(0).
$$

The program uses the product rule and $d\Theta=\Theta\,d\log\Theta$. For the direct minimum it tries all potentially contributing monomials in the $b_j$ through degree $N$. Parity, vanishing at zero and the displayed congruence remove zero entries. Finding a unit ends a search since these entries are integers. This computation uses no predicted Frobenius costs.

For $\nu=(3,3,3,3)$ the values at zero are

$$
\partial^\nu\Theta=294372817920000,\qquad
\partial^\nu(\Theta b_2b_3)=4733571406233600 .
$$

They have 3-adic valuations 4 and 2 respectively. The second exhibits the minimum. In each of the last three rows, the third iterate alone fills all derivatives in the unique optimum, so the bound certifies equality.

| Prime | Orders in cycle order | $S$ | Bound from Section 4 | $j_p$ | $v(\partial^\nu\Theta(0))$ |
|---:|:---|---:|---:|---:|---:|
| 3 | $(3,1,0,0)$ | $9/20$ | 0 | 0 | 0 |
| 3 | $(3,3,3,3)$ | 0 | $3/2$ | 2 | 4 |
| 3 | $(4,4,4,4)$ | 0 | 0 | 0 | 0 |
| 13 | $(169,13,0,0)$ | $2197/2040$ | 1 | 1 | 1 |
| 3 | $(27,0,0,1)$ | $183/20$ | 9 | 9 | 9 |
| 3 | $(54,0,0,2)$ | $183/10$ | 18 | 18 | 18 |
| 3 | $(81,0,0,3)$ | $549/20$ | 28 | 28 | 28 |

### The same orders in a different arrangement

For a four-cycle compare $(p,p,1,1)$ with $(p,1,p,1)$. Both have $S=0$ because every source has order at most $p$ and every destination has order at least one. Both start with $\sum_i\lfloor\nu_i/p\rfloor=2$. Only the two positions with order $p$ can send a term. When adjacent, the incoming term uses one of the $p$ derivatives needed by the second sender. One move fits, but two cannot. When opposite, the two terms use disjoint pairs and both fit. This yields image ideals $p\mathcal O$ and $\mathcal O$, respectively.

[FourCycle.lean](FourCycle.lean) proves these two images for the finite convolution in [Note 3](verification.md) under its unit-weight hypothesis. The combinatorial calculation only needs $p>1$. Applying it to the theta lattice requires the CM and frame hypotheses in Section 1.

There is also a check directly on the curve. Keep the same function $F=\Theta(1+b_3^2)$ with the Fourier parameters defined above. At 3 the ordinary derivatives are

$$
\partial^{(3,3,1,1)}F(0)=-41\,136\,291\,840,\qquad
\partial^{(3,1,3,1)}F(0)=4\,721\,728\,000.
$$

Their respective valuations are 1 and 0. At 13, orders $(13,13,1,1)$ and $(13,1,13,1)$ give the same pair of valuations. At both primes `check_seating` in [verify_jets.py](verify_jets.py) computes these witnesses and checks their optimality by direct enumeration of the parameter generators.

### Reproduction and coverage

Run the [calculation](integral_jets.py) and the [checks](verify_jets.py) from the same directory with Python 3.10 or later. They use only the standard library.

```sh
python3 integral_jets.py
python3 verify_jets.py
```

* At $p=3$ all $9^4=6561$ indices in the first range agree with the exact formula. This check uses the actual theta coefficients and takes minima over lower monomials using the integral coordinate argument from 3.1.
* Separately, the program computes the minimum directly using the $b_j$ for all 3,060 orders of total degree at most 14 at **each** prime. All 2,556 in range at 3 and all 3,060 at 13 agree with Section 1. The general bound always holds. After rounding it up, the answer at 3 is still one higher in 517 cases. At 13 there are no gaps in this small sample.
* As a univariate check, put $R_0=\vartheta\exp(-az^D/p-bz^{pD}/p^2)$. For each prime the program checks $a\equiv b\equiv-1\bmod p$ and $v(Y^{(n)}(0))\ge\lfloor n/p\rfloor$ for $Y=h,R_0$ through $4(p^2-1)$, respectively 32 and 672. This implies integrality after substituting each $L_r$ throughout the four-variable truncation since $v(\nu!)\le\lfloor|\nu|/p\rfloor$ there. It is independent of the three-input argument. The program does not enumerate $169^4$ indices at 13.

## 6. What this suggests for absolute shtuki

The two pieces of data that survive the test are the **position of the Frobenius translates of the leg** and the **shared filtration on the derivatives at each place**. The first recovers the continuous degree used in the prime sum. The second turns that degree into the image of an actual integral jet map in a finite range. The four-cycle shows why keeping separate comparison lengths alone loses information.

A further test would be to identify the lattice of *allowed source sections* inside $\mathcal L$ and transport the marked Hecke operator through that identification. A successful comparison must recover its elementary divisors as well as the image ideal. The present calculation does not construct this map, handle ramification, or provide the global metric and gluing over $\mathrm{Spec}\,\mathbb Z$.

[guide]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/GUIDE.md
[partners]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/ThetaProducts.lean#L108-L147
[sum]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Size/PrimeMeasures.lean#L55-L81
[resolution]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/Resolution.lean#L115-L128
[frame]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/ThetaProducts.lean#L244-L276
[least]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Sharpness/LeastValuation.lean#L153-L157
[onto]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L568-L571
[xi]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L665-L676
[xisum]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L219-L236
[prism]: https://people.mpim-bonn.mpg.de/scholze/prisms.pdf#page=2
[CM]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/Sigma/Basic.lean#L648-L705
[add]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/Integrality/LogTheta.lean#L576-L599
[x]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/FormalGroup/IntegralParameter.lean#L264-L277
[below]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/FormalGroup/FormalParameter.lean#L333-L343
[addition]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/Sigma/ThetaSections.lean#L288-L303
[square]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/Sigma/ThetaSections.lean#L358-L371
[flat]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/Exponent.lean#L209-L250
[lead]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/Exponent.lean#L570-L594
[AH]: https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/robert.pdf#page=404
[normal]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Divisibility/NormalForm.lean#L49-L67
[normalexist]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/ThetaProducts.lean#L459-L497
[near]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Sharpness/NearPairs.lean#L340-L358
[count]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Divisibility/Count.lean#L710-L736
[cases]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Sharpness/Cases.lean#L11-L33
[sharp]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Sharpness/BoundAttained.lean#L529-L549
[mark]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Divisibility/MarkOperator.lean#L14-L53
[loss]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L505-L518
[curve]: https://math.mit.edu/classes/18.783/2025/ProblemSet9.pdf#page=1
[log]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/Integrality/LogTheta.lean#L203-L211
[sigma]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/Sigma/Basic.lean#L470-L485
[expansion]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/Exponent.lean#L703-L718
[scaled]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/FormalGroup/FormalParameter.lean#L308-L332
