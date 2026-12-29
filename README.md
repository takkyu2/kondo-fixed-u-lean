# Interacting-Electron RKKY Néel Order and Thermal Phase Boundaries in a Half-Filled π-Flux Kondo–Hubbard Lattice

This Lean 4.36.0 formalization proves electron-mediated
Ruderman–Kittel–Kasuya–Yosida (RKKY) Néel long-range order, two-sided
$O(g^2)$ thermal magnetic phase boundaries with joint free-energy
nonanalyticity, and zero-field canonical/grand-canonical ensemble equivalence
at **fixed positive on-site Hubbard repulsion** ($0 < u \le 2^{-253}$, all
$0 < g \le 2^{-72}$, including the genuinely interacting-electron limit
$g \ll u$) in the pure half-filled spin-1/2 Kondo lattice with **no direct
Heisenberg exchange between localized spins** ($J_H = 0$).

Adapting the 114 upstream Doniach-regime theorems (strong-coupling Kondo
singlet gaps, finite-volume uniqueness and strict spin signs, zero-temperature
$u = 0$ honeycomb Néel order, and weak-repulsion $0 \le u \le g/8$ cubic
thermal windows) from the companion formalization
[`takkyu2/kondo-qpt-lean`](https://github.com/takkyu2/kondo-qpt-lean)
([Hexagon 2612.08655](https://hexagonmath.org/2612.08655), Zenodo
[10.5281/zenodo.25667881](https://doi.org/10.5281/zenodo.25667881)), this
repository adds **42 new public theorems** (156 public theorems total across
2,736 proof modules in [`Kondo/`](Kondo/)) addressing the fixed-repulsion
weak-exchange limit $g \downarrow 0$ and the complete thermal phase-boundary
structure on periodic $\pi$-flux cubic tori `Cube m`.

## Microscopic model and conventions

On a finite site set $V$, each site carries one spin-1/2 itinerant electron
orbital and one localized spin-1/2 moment, giving an $8$-dimensional local
Hilbert space in the basis order
$\lvert \uparrow\Downarrow\rangle$,
$\lvert \downarrow\Uparrow\rangle$,
$\lvert \uparrow\Uparrow\rangle$,
$\lvert \downarrow\Downarrow\rangle$,
$\lvert \varnothing\Uparrow\rangle$,
$\lvert \varnothing\Downarrow\rangle$,
$\lvert \uparrow\downarrow\Uparrow\rangle$,
$\lvert \uparrow\downarrow\Downarrow\rangle$
(with $\uparrow$ created to the left of $\downarrow$ in a doublon). All
observables in the statements are represented by real matrices in the
occupation basis $\mathrm{Config}(V) = V \to \mathrm{Fin}\ 8$, and energies
are measured in units of the hopping amplitude $t = 1$. Given an injective
Jordan–Wigner site ordering $o : V \to \mathbb{N}$ and a real symmetric
hopping matrix $J : V \times V \to \mathbb{R}$, the Hamiltonian
([`H`](Challenge.lean#L38)) is

$$
H(o, J, g, u)
  = -\sum_{i,j \in V} \sum_{\sigma \in \lbrace \uparrow, \downarrow \rbrace}
      J_{ij}\thinspace c_{i\sigma}^\dagger c_{j\sigma}
    + \sum_{i \in V} \left(
        g\thinspace \mathbf{s}_i \cdot \mathbf{S}_i
        + \frac{u}{2}\thinspace (n_i - 1)^2
      \right),
$$

where $c_{i\sigma}$ obeys the canonical anticommutation relations
([`car`](Challenge.lean#L89), [`car_mixed`](Challenge.lean#L91)),
$`\mathbf{s}_i`$ and $`\mathbf{S}_i`$ are the local electron and localized
spin-1/2 operators, $Q_i = n_i - 1$ is the centered site charge (`charge`),
and $Q_{\mathrm{tot}} = \sum_i Q_i$ (`totalQ`). Since
$\tfrac{u}{2}(n_i - 1)^2 = u(n_{i\uparrow} - \tfrac{1}{2})(n_{i\downarrow} - \tfrac{1}{2}) + \tfrac{u}{4}$,
$u$ is the standard particle-hole symmetric Hubbard repulsion strength.
A real state $\omega$ (`State`) satisfies $\omega(1) = 1$,
$\omega(A^{\mathsf{T}}) = \omega(A)$, and $\omega(A^{\mathsf{T}} A) \ge 0$;
exact half filling (`Half`) is $\omega(Q_{\mathrm{tot}}^2) = 0$ (equivalent
to $\omega(Q_{\mathrm{tot}} A) = 0$ by [`half_iff`](Challenge.lean#L142)).
At positive temperature $T > 0$, [`gibbs`](Challenge.lean#L323) takes a
Boolean switch `canonical` (`true` for exact half filling $Q_{\mathrm{tot}} = 0$,
`false` for the symmetric grand-canonical trace). For a real profile
$f : V \to \mathbb{R}$, $M(f) = \sum_i f_i S_i^z$ (`M f`) and
$W_{ij} = \omega(S_i^z S_j^z)$ (`zz`). The two periodic lattice families are:

* **$\pi$-flux cubic tori** [`Cube m`](Challenge.lean#L76):
  $`(\mathbb{Z}_{4m+6})^3`$ ($N = (4m+6)^3$ sites, coordination $6$,
  gauge-signed nearest-neighbor hopping [`cubeJ m`](Challenge.lean#L81) with
  flux $\pi$ through every oriented elementary face including periodic seams,
  [`plaquette`](Challenge.lean#L95), and staggered sign
  $\eta(x) = \prod_{a=1}^3 (-1)^{x_a}$).
* **Zero-flux honeycomb tori** [`Honey L`](Challenge.lean#L68):
  $`\mathrm{Bool} \times \mathbb{Z}_{L+3} \times \mathbb{Z}_{L+3}`$
  ($2(L+3)^2$ sites, coordination $3$, uniform hopping $J_{ij} = 1$,
  sublattice sign $\eta = \pm 1$).

## New fixed-repulsion and thermal phase-boundary results (42 theorems)

On the $\pi$-flux cubic lattice, canonical half-filled and symmetric
grand-canonical free energies per site converge to a common bulk limit
$F(T, h) = f(g, u, T, h)$ ([`freeBulk`](Challenge.lean#L622)) in a staggered
field $-h M(\eta)$, defining the spontaneous staggered magnetization
$m(T) = m(g, u, T) = \lim_{h \downarrow 0} [F(T, 0) - F(T, h)] / h \in [0, 1/2]$
([`cubeMagnetization`](Challenge.lean#L623)) and upper ordering endpoint
$T_c(g, u) = \sup\lbrace T > 0 : m(g, u, T) > 0 \rbrace$
([`cubeTc`](Challenge.lean#L630)).

**1. Fixed positive repulsion RKKY corridor and joint free-energy nonanalyticity.**
Fix any $0 \le u \le 2^{-253}$ (in particular any small positive $u > 0$,
independent of $g$). For **every** $0 < g \le 2^{-72}$ (including the
genuinely interacting-electron regime $g \ll u$):

* **Two-sided $O(g^2)$ window and asymptotics:**
  $m(g, u, T) \ge 0.02$ for all $0 < T \le g^2 / 160$
  ([`cube_fixed_u_window`](Challenge.lean#L702),
  [`cube_fixed_u_amplitude`](Challenge.lean#L813)), while $m(g, u, T) = 0$ for
  all $T \ge 2^{59} g^2$ (the upper bound holds for all
  $0 \le u \le 2^{-131}$, [`cube_fixed_u_upper`](Challenge.lean#L694)), giving
  $$
  \frac{g^2}{160} \le T_c(g, u) \le 2^{59} g^2,
  \qquad
  T_c(g, u) = \Theta(g^2),
  \qquad
  \lim_{g \downarrow 0} \frac{\log T_c(g, u)}{\log g} = 2
  $$
  ([`cube_fixed_u_asymptotics`](Challenge.lean#L710)).
* **Joint $(T, h)$ nonanalyticity at every positive boundary point:**
  For all $g, u \ge 0$, $F(T, h)$ is jointly concave on
  $\lbrace T > 0 \rbrace \times \mathbb{R}$, even in $h$, Lipschitz with
  constants $(\log 8, 1/2)$, and has left/right $h$-slopes $\pm m(T)$ at
  $h = 0$ ([`cube_free_energy`](Challenge.lean#L771)). In the fixed-repulsion
  window, the positive boundary
  $B = \lbrace t > 0 : t \in \partial O \rbrace$ of
  $O = \lbrace t > 0 : m(g, u, t) > 0 \rbrace$ is compact, lies inside
  $[g^2/160, 2^{59} g^2]$ with $\min B = \inf\lbrace t > 0 : m(g, u, t) = 0 \rbrace$
  and $\max B = T_c(g, u)$, and at **every** $t \in B$ the two-variable free
  energy $F(T, h)$ is neither $C^1$ nor real analytic at $(t, 0)$
  ([`cube_fixed_u_transition`](Challenge.lean#L779)). Any selection
  $\theta(g) \in B(g, U(g))$ with $U(g) \in [0, 2^{-253}]$ has
  $\theta(g) = \Theta(g^2)$ and logarithmic exponent $2$
  ([`cube_fixed_u_frontier`](Challenge.lean#L791)).
* **Leading Curie response and finite-box probes:**
  On the hot side ($0 \le u \le 2^{-131}$, $0 < g \le 2^{-72}$,
  $T \ge 2^{82} g^2$, sharpened to $T \ge 2^{59} g^2$ for $g \le 2^{-128}$),
  the field response approaches $h f_i / (4T)$ per site and $h^2 / (8T)$ in
  bulk free energy, equal-time correlation row sums obey
  $\sum_j \lvert W_{ij} \rvert \le 1/4 + 2^{67} g^2 / T$ (or $2^{59} g^2 / T$
  for $g \le 2^{-128}$), and zero-field variance obeys an $O(N \log N)$ bound
  in both ensembles ([`cube_fixed_u_curie`](Challenge.lean#L718),
  [`cube_fixed_u_static`](Challenge.lean#L723),
  [`cube_fixed_u_disorder`](Challenge.lean#L726),
  [`cube_fixed_u_edge`](Challenge.lean#L741),
  [`cube_fixed_u_variance`](Challenge.lean#L755)). Finite-box free energies
  differ from $F(T, h)$ by at most $(24 + 4T)/L$ uniformly in $h$, giving
  convergence of finite-box moments for $h_m \downarrow 0$ with
  $L_m h_m \to \infty$ and a single field window
  $2^{12} g^2 / L^2 \le h \le g^2 / L$ separating cold and hot boxes
  ([`cube_magnetization_limit`](Challenge.lean#L735),
  [`cube_fixed_u_field`](Challenge.lean#L747),
  [`cube_fixed_u_joint`](Challenge.lean#L760)).

**2. Zero-temperature $\pi$-flux cubic Néel order and variational fluctuation bounds.**
For fixed $0 \le u \le 2^{-253}$ and $0 < g \le 2^{-72}$:

* On every finite $\pi$-flux cube, both Gibbs ensembles converge to the same
  unique half-filled ground state as $T \downarrow 0$; thermodynamic
  ground-state spin-correlation limits $W$ exist, and **every** such limit has
  a site-independent infinite-distance staggered tail
  $$
  \lim_{j \to \infty} \eta_i \eta_j W_{ij} = b,
  \qquad
  0.0004 \le b \le \frac{1}{4}
  $$
  ([`cube_fixed_u_ground`](Challenge.lean#L794)).
* For all $g, u \ge 0$ and any $\theta_m \to T > 0$, a relative-entropy
  variational bound proves
  $\limsup \langle M(f)^2 \rangle / N^2 \le m(T)^2$ in both ensembles for
  every bounded profile $\lvert f_i \rvert \le 1$
  ([`cube_fluctuations`](Challenge.lean#L806)), upgrading the cold-window
  magnetization bound from $0.00012$ to $m(g, u, T) \ge 0.02$
  ([`cube_fixed_u_amplitude`](Challenge.lean#L813)).
* In the symmetric grand ensemble along arbitrary positive temperature
  sequences $\theta_m > 0$, every local correlation limit has a staggered
  tail equal to the subsequential limit of $\langle M^2 \rangle / N^2$
  ([`cube_fixed_u_thermal`](Challenge.lean#L798)), with attained least and
  greatest tails $\liminf b_m$ and $\limsup b_m$
  ([`cube_fixed_u_tails`](Challenge.lean#L823),
  [`cube_fixed_u_neel`](Challenge.lean#L831),
  [`cube_fixed_u_neel_limit`](Challenge.lean#L842)).
* Exact linear-response differentiation gives
  $0 \le \langle M(f)^2 \rangle - T \chi_N(f) \le D/(6T) \le g \sum_i f_i^2 / (24T)$
  in both ensembles ([`cube_linear_response`](Challenge.lean#L848)), forcing
  equality of $\liminf$ and $\limsup$ for $T \chi_N / N^2$ and
  $\langle M^2 \rangle / N^2$ ([`cube_susceptibility_limit`](Challenge.lean#L857))
  together with explicit cold/hot susceptibility bounds
  ([`cube_fixed_u_susceptibility`](Challenge.lean#L865)).

**3. Explicit magnetization-level envelope and zero-field finite-box probability crossing.**
From exact localized-spin decoupling at $g = 0$
([`spin_decoupling`](Challenge.lean#L873)) and free-energy concavity, for all
$0 < g < 2^{-72}$, $0 \le u \le 2^{-253}$, and $T > 0$,

$$
T\thinspace m(g, u, T)^2 \le 0.141\thinspace g^2
$$

([`cube_fixed_u_envelope`](Challenge.lean#L875)). For every level
$a \in (0, 0.02]$, the highest temperature
$\tau(a) = \sup\lbrace T > 0 : m(g, u, T) \ge a \rbrace$ is **attained**,
fails field differentiability at $h = 0$, satisfies
$g^2 / 160 \le \tau(a) \le \min(T_c(g, u), 0.141\thinspace g^2 / a^2)$
(in particular $\tau(0.02) \le 352.5\thinspace g^2$), and increases to
$T_c(g, u)$ as $a \downarrow 0$ ([`cube_fixed_u_level`](Challenge.lean#L880)).

For all $g, u \ge 0$, the zero-field upper-tail probabilities
$P_N(a) = \Pr_0(M / N \ge a)$ and moment generating function
$Y_N(h) = \langle e^{h M / T} \rangle_0$ reconstruct $m(T)$, the entire
ordered set, and $T_c(g, u)$ in either ensemble
([`cube_magnetic_tail`](Challenge.lean#L886),
[`cube_zero_field`](Challenge.lean#L894),
[`cube_moment_limit`](Challenge.lean#L899)). Combining the polynomial
ensemble comparison $(N+1)^{-1} \le \langle w(M(f)) \rangle_{\mathrm{can}} / \langle w(M(f)) \rangle_{\mathrm{grand}} \le N + 1$
([`cube_spin_weights`](Challenge.lean#L906)) with the envelope bound gives,
for $0 < g \le 2^{-73}$, $0 \le u \le 2^{-253}$, and both ensembles:

$$
T \le \frac{g^2}{160} \implies P_N(0.0199) \ge \frac{0.00000798}{N + 1}
  \quad (m \ge 10^{64},\ m g \ge 2 \cdot 10^{21}),
\qquad
T \ge 360\thinspace g^2 \implies P_N(0.0199) \le (N + 1) e^{-g N / 10^6}
  \quad (\text{all } m)
$$

([`cube_fixed_u_events`](Challenge.lean#L912)), trapping the last crossing of
$10^{-6}/(N+1)$ strictly inside $(g^2/160, 360 g^2)$ with logarithmic
exponent $2$ along joint $g \to 0$, $m g \ge 2 \cdot 10^{21}$
([`cube_fixed_u_crossing`](Challenge.lean#L918)).

**4. Half-filling charge concentration and zero-field ensemble equivalence.**
For all $g \ge 0$, $u > 0$, and $T > 0$ with $3g/4 + u/2 \le 1$, the
grand-canonical probability $p_0 = Z_{\mathrm{can}} / Z_{\mathrm{grand}}$ of
exact half filling obeys the two-sided local central-limit window

$$
\frac{1}{8\sqrt{1 + 2T/u}\thinspace \sqrt{N}} \le p_0 \le \frac{A(T)}{\sqrt{N}},
$$

yielding a volume-independent spin-law comparison
$\Omega_{\mathrm{grand}}(w(M(f))) \le C(u, T)\thinspace \Omega_{\mathrm{can}}(w(M(f)))$
for every $w \ge 0$ ([`cube_charge_window`](Challenge.lean#L926)) and a
reverse second-moment comparison
$\Omega_{\mathrm{can}}(M(f)^2) \le K(u, T)(\Omega_{\mathrm{grand}}(M(f)^2) + \sum_i f_i^2)$
that is bidirectional without an additive term for staggered spins and
absolute correlation row sums ([`cube_spin_comparison`](Challenge.lean#L941)).
Consequently, for fixed $0 < u \le 2^{-253}$ (and $0 < u \le 2^{-131}$ on the
hot side):

* **Exact canonical half filling** inherits volume-independent cold lower
  bounds on $\langle M^2 \rangle / N^2$, $\chi_N / N^2$, and $P_N(a)$
  ([`cube_fixed_u_canonical`](Challenge.lean#L933)), as well as
  logarithm-free hot upper and lower bounds on correlation row sums,
  $\langle M(f)^2 \rangle$, and $T \chi_N(f)$
  ([`cube_fixed_u_canonical_high`](Challenge.lean#L946)).
* At every positive limiting temperature $\theta_m \to T > 0$ (even allowing
  the ensemble to vary arbitrarily with $m$), every local correlation limit
  $W$ has a site-independent infinite-distance staggered tail equal to the
  subsequential limit of $\langle M^2 \rangle / N^2$, both extremal tails are
  attained, and the positivity sets of $\liminf$ and $\limsup$ agree across
  both ensembles and with $T \chi_N / N^2$
  ([`cube_spin_limits`](Challenge.lean#L954),
  [`cube_thermal_tails`](Challenge.lean#L975)).
* Hence the lower and upper zero-field ordering thresholds are completely
  ensemble-independent, satisfy
  $g^2 / 160 \le T_- \le T_+ \le T_c(g, u) \le 2^{59} g^2$, produce joint
  free-energy nonanalyticity at all positive boundary points, and share
  weak-coupling logarithmic exponent $2$
  ([`cube_fixed_u_canonical_neel`](Challenge.lean#L963),
  [`cube_fixed_u_canonical_limit`](Challenge.lean#L985)).

**Scope and open questions.** The two-sided fixed-repulsion corridor requires
small repulsion $u \le 2^{-253}$ (and $u \le 2^{-131}$ on the hot side), while
the volume-independent canonical comparison requires $u > 0$ with constants that
may grow as $T \downarrow 0$. Uniqueness and order of thermal transitions,
equality among $T_-$, $T_+$, and $T_c(g, u)$, convergence of $T_c(g, u) / g^2$
as $g \downarrow 0$, univariate nonanalyticity of $T \mapsto F(T, 0)$ at
$h = 0$, finite-$u$ honeycomb Néel order, and zero-flux square/cubic lattice
order remain open.

[Independent specification](Challenge.lean) · [Proof entry point](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification record](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems (156 total)

All 156 public theorems are independently specified in
[`Challenge.lean`](Challenge.lean) (992 physical lines, 101,294 bytes, sole
import `Mathlib`, with one `by sorry` placeholder per theorem slot) and proved
without importing `Challenge.lean` by [`Solution.lean`](Solution.lean) and the
2,736 modules in [`Kondo/`](Kondo/), using zero `sorry` placeholders and only
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Parts A–E: New fixed-repulsion, phase-boundary, envelope, and canonical equivalence theorems (theorems 115–156)

#### A. Fixed positive repulsion $O(g^2)$ window, Curie response, and finite-box probes

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`cube_fixed_u_upper`](Challenge.lean#L694) | Vanishing $m(g,u,T) = 0$ for $T \ge 2^{59} g^2$ on the full rectangle $0 \le u \le 2^{-131}$, $0 < g \le 2^{-72}$, and $T_c(g,u) \to 0$ as $g \downarrow 0$. | [FixedUpper.lean](Kondo/FixedUpper.lean#L28) |
| [`cube_fixed_u_mixed`](Challenge.lean#L697) | Fixed-$u$ mixed spin response ($\le 0.094 g$, Dirichlet $\le 0.094 g^2 \sum f_i^2$ for all $T > 0$; bubble error $\le g/2^{76}$ for $T \le 2^{-180}$) at $0 < g \le 2^{-250}$, $0 \le u \le 2^{-253}$. | [FixedMixed.lean](Kondo/FixedMixed.lean#L21) |
| [`cube_fixed_u_window`](Challenge.lean#L702) | **Flagship fixed-$u$ corridor:** for every fixed $0 \le u \le 2^{-253}$ and all $0 < g \le 2^{-72}$, cold squared order $\ge 0.0004$, $m(g,u,T) \ge 0.00012$, hot $m = 0$, and $T_c(g,u) \in [g^2/160, 2^{59} g^2]$. | [FixedWindow.lean](Kondo/FixedWindow.lean#L24) |
| [`cube_fixed_u_asymptotics`](Challenge.lean#L710) | Weak-exchange scaling $T_c(g,u) = \Theta(g^2)$, $T_c \to 0$, $\log T_c / \log g \to 2$, and $\liminf/\limsup$ of $T_c/g^2$ in $[1/160, 2^{59}]$. | [FixedAsymptotics.lean](Kondo/FixedAsymptotics.lean#L21) |
| [`cube_fixed_u_curie`](Challenge.lean#L718) | Exact leading Curie site response $h f_i / (4T)$ and bulk free-energy drop $h^2 / (8T)$ for $0 < g \le 2^{-72}$, $0 \le u \le 2^{-131}$, $T \ge 2^{82} g^2$. | [FixedCurie.lean](Kondo/FixedCurie.lean#L22) |
| [`cube_fixed_u_static`](Challenge.lean#L723) | Equal-time correlation row sum $\le 1/4 + 2^{67} g^2 / T$ and quadratic-form accuracy $\lvert \langle M(f)^2 \rangle - \frac{1}{4}\sum f_i^2 \rvert \le (2^{67} g^2/T)\sum f_i^2$. | [FixedStatic.lean](Kondo/FixedStatic.lean#L21) |
| [`cube_fixed_u_disorder`](Challenge.lean#L726) | Both-ensemble $O(N \log N)$ zero-field variance bound $\max(3.012 N r, 6 r^2/(2^{22} g)^2)$ and vanishing $\langle M(f_m)^2 \rangle / N_m^2 \to 0$ for $T \ge 2^{82} g^2$. | [FixedDisorder.lean](Kondo/FixedDisorder.lean#L21) |
| [`cube_magnetization_limit`](Challenge.lean#L735) | Uniform free-energy error $(24 + 4T)/L$ and convergence of finite-box moments to $m(g,u,T)$ in either ensemble when $b_m \downarrow 0$ and $L_m b_m \to \infty$ (unconditional if $m = 0$). | [CubeMagnetizationLimit.lean](Kondo/CubeMagnetizationLimit.lean#L23) |
| [`cube_fixed_u_edge`](Challenge.lean#L741) | Extension of leading Curie, bulk pressure, and static correlation bounds down to $T \ge 2^{59} g^2$ (error coefficient $2^{59}$) for $0 < g \le 2^{-128}$, $0 \le u \le 2^{-131}$. | [FixedEdge.lean](Kondo/FixedEdge.lean#L21) |
| [`cube_fixed_u_field`](Challenge.lean#L747) | Single weak field window $2^{12} g^2 / L^2 \le h \le g^2 / L$ separating cold ($\ge 0.00012$) and hot ($\le 128/L$) finite-box moments and last level crossings in $(g^2/160, 2^{59} g^2)$. | [FixedField.lean](Kondo/FixedField.lean#L22) |
| [`cube_fixed_u_variance`](Challenge.lean#L755) | Both-ensemble zero-field variance bound $\max(15.012 N r, 6 r^2/(2^{22} g)^2)$ down to $T \ge 2^{59} g^2$ for $0 < g \le 2^{-128}$, $0 \le u \le 2^{-131}$. | [FixedVariance.lean](Kondo/FixedVariance.lean#L21) |
| [`cube_fixed_u_joint`](Challenge.lean#L760) | Joint $g \to 0$ and $m \to \infty$ ($m g \ge 2 \cdot 10^{21}$) scaling with fixed or varying $U_m \in [0, 2^{-253}]$, giving exponent $2$ for both $T_c$ and the finite-box $0.0001$ crossing. | [FixedJoint.lean](Kondo/FixedJoint.lean#L22) |

#### B. Joint $(T, h)$ free-energy concavity and phase-boundary singularities

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`cube_free_energy`](Challenge.lean#L771) | Joint concavity, symmetry, Lipschitz continuity $(\log 8, 1/2)$, one-sided $h$-slopes $\pm m(T)$, cusp characterization of $m(T) > 0$, and upper semicontinuity of $m(T)$ for all $g, u \ge 0$. | [CubeFreeEnergy.lean](Kondo/CubeFreeEnergy.lean#L18) |
| [`cube_fixed_u_transition`](Challenge.lean#L779) | **Flagship boundary theorem:** compactness of $B = \lbrace t > 0 : t \in \partial O \rbrace \subseteq [g^2/160, 2^{59} g^2]$, $\min B = \inf Z$, $\max B = T_c(g,u)$, failure of both $C^1$ and real analyticity of $F(T, h)$ at every $(t, 0)$ ($t \in B$), and continuity characterization. | [FixedTransition.lean](Kondo/FixedTransition.lean#L20) |
| [`cube_fixed_u_frontier`](Challenge.lean#L791) | Any weak-coupling selection $\theta(g) \in B(g, U(g))$ ($U(g) \in [0, 2^{-253}]$) satisfies $\theta(g) = \Theta(g^2)$, $\theta(g) \to 0$, and $\log \theta(g) / \log g \to 2$. | [FixedFrontier.lean](Kondo/FixedFrontier.lean#L20) |

#### C. Zero-temperature $\pi$-flux cubic Néel order, fluctuation upgrade, and linear response

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`cube_fixed_u_ground`](Challenge.lean#L794) | **Flagship $T = 0$ cubic theorem:** convergence of both Gibbs ensembles to the ground state as $T \downarrow 0$, $\langle M^2 \rangle / N^2 \ge 0.0004$, and staggered correlation tail $b \in [0.0004, 1/4]$ in every ground-state local limit. | [FixedGround.lean](Kondo/FixedGround.lean#L21) |
| [`cube_fixed_u_thermal`](Challenge.lean#L798) | Thermal local limits along arbitrary positive $\theta_m > 0$ in the grand ensemble: staggered tail equals subsequential limit of $\langle M^2 \rangle / N^2$, with $b \ge 0.0004$ (cold) and $b = 0$, $\sum_j \lvert W_{ij} \rvert \le 1024$ (hot). | [FixedThermal.lean](Kondo/FixedThermal.lean#L22) |
| [`cube_fluctuations`](Challenge.lean#L806) | Variational finite-box fluctuation inequality for all $g, u \ge 0$ and both ensembles, forcing $\limsup \langle M(f)^2 \rangle / N^2 \le m(T)^2$ for every $\lvert f_i \rvert \le 1$. | [CubeFluctuations.lean](Kondo/CubeFluctuations.lean#L17) |
| [`cube_fixed_u_amplitude`](Challenge.lean#L813) | Upgraded spontaneous magnetization lower bound $m(g, u, T) \ge 0.02$ on $0 < T \le g^2 / 160$, and $b \le m(T)^2$ for every grand local limit at $\theta_m \to T > 0$. | [FixedAmplitude.lean](Kondo/FixedAmplitude.lean#L20) |
| [`cube_fixed_u_tails`](Challenge.lean#L823) | Attainment of $\liminf b_m$ and $\limsup b_m$ as least and greatest infinite-distance staggered tails across all grand local limits at fixed $T > 0$. | [FixedTails.lean](Kondo/FixedTails.lean#L19) |
| [`cube_fixed_u_neel`](Challenge.lean#L831) | Ordering thresholds $g^2/160 \le T_- \le T_+ \le T_c(g,u) \le 2^{59} g^2$ in the grand ensemble and joint free-energy nonanalyticity at all positive boundary points of any intermediate $p \in [l, r]$. | [FixedNeel.lean](Kondo/FixedNeel.lean#L20) |
| [`cube_fixed_u_neel_limit`](Challenge.lean#L842) | Weak-coupling $\Theta(g^2)$ scaling and logarithmic exponent $2$ for any threshold $\theta(g) \in [T_-(g), T_+(g)]$. | [FixedNeelLimit.lean](Kondo/FixedNeelLimit.lean#L20) |
| [`cube_linear_response`](Challenge.lean#L848) | Exact finite-volume field derivative and double-commutator comparison $0 \le \langle M(f)^2 \rangle - T \chi_N(f) \le D/(6T) \le g \sum f_i^2 / (24T)$ plus Bogoliubov-type lower bound in both ensembles. | [CubeLinearResponse.lean](Kondo/CubeLinearResponse.lean#L18) |
| [`cube_susceptibility_limit`](Challenge.lean#L857) | Equality of $\liminf$ and $\limsup$ for $T \chi_N / N^2$ and $\langle M^2 \rangle / N^2$ at every $\theta_m \to T > 0$ and arbitrary ensemble sequence $c_m$ (all $g, u \ge 0$). | [CubeSusceptibilityLimit.lean](Kondo/CubeSusceptibilityLimit.lean#L18) |
| [`cube_fixed_u_susceptibility`](Challenge.lean#L865) | Explicit cold susceptibility lower bound $\chi_N / N^2 \ge 0.0004 / (T + 235 g^2 / N)$, hot upper bound $T \chi_N \le 1024 N$, and both-ensemble $O(N \log N)$ bound for $g \le 2^{-250}$. | [FixedSusceptibility.lean](Kondo/FixedSusceptibility.lean#L21) |

#### D. Explicit magnetization-level envelope and zero-field large-deviation / finite-box crossings

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`spin_decoupling`](Challenge.lean#L873) | Exact $g = 0$ partition factorization $Z(H(0, u) - s M(f)) = Z(H(0, u)) \prod_i \cosh(s f_i / (2T))$ and vanishing exchange expectation in both ensembles. | [SpinDecoupling.lean](Kondo/SpinDecoupling.lean#L18) |
| [`cube_fixed_u_envelope`](Challenge.lean#L875) | **Flagship envelope bound:** $T m(g,u,T)^2 \le 0.141 g^2$, $s m(g,u,T) \le 0.282 g^2 + s^2 / (8T)$, and $\limsup \langle M(f)^2 \rangle / N^2 \le 0.141 g^2 / T$ for all $0 < g < 2^{-72}$, $0 \le u \le 2^{-253}$, $T > 0$. | [FixedEnvelope.lean](Kondo/FixedEnvelope.lean#L20) |
| [`cube_fixed_u_level`](Challenge.lean#L880) | Attainment and field nondifferentiability of $\tau(a) = \sup\lbrace T > 0 : m(g,u,T) \ge a \rbrace \in [g^2/160, \min(T_c, 0.141 g^2/a^2)]$ for $0 < a \le 0.02$, $\tau(0.02) \le 352.5 g^2$, and $\tau(a) \uparrow T_c(g,u)$ as $a \downarrow 0$. | [FixedLevel.lean](Kondo/FixedLevel.lean#L20) |
| [`cube_magnetic_tail`](Challenge.lean#L886) | Zero-field large-deviation characterization of $m(T)$ from subexponential ($`a < m(T)`$) versus exponential ($`a > m(T)`$) decay of $P_N(a) = \Pr_0(M/N \ge a)$ for all $g, u \ge 0$ and either ensemble. | [CubeMagneticTail.lean](Kondo/CubeMagneticTail.lean#L17) |
| [`cube_zero_field`](Challenge.lean#L894) | Exact identification of the ordered set $\lbrace T > 0 : m(g,u,T) > 0 \rbrace$ and $T_c(g,u)$ solely from zero-field tail probabilities $P_N(a)$ in either ensemble (all $g, u \ge 0$). | [CubeZeroField.lean](Kondo/CubeZeroField.lean#L18) |
| [`cube_moment_limit`](Challenge.lean#L899) | Two-sided Golden–Thompson / double-commutator comparison for $Y_N(h) = \langle e^{h M/T} \rangle_0$ and recovery $T \log Y_N(h)/(Nh) \to m(T)$ as $h \downarrow 0$, $L h \to \infty$ (unconditional if $m = 0$). | [CubeMeasurement.lean](Kondo/CubeMeasurement.lean#L18) |
| [`cube_spin_weights`](Challenge.lean#L906) | Bidirectional $(N+1)$-factor comparison between canonical and grand zero-field expectations of $w(M(f))$ ($w \ge 0$) and exact spin-flip symmetry for all $g, u \ge 0$, $T > 0$. | [CubeSpinWeights.lean](Kondo/CubeSpinWeights.lean#L17) |
| [`cube_fixed_u_events`](Challenge.lean#L912) | Explicit finite-box zero-field probability separation for $0 < g \le 2^{-73}$, $0 \le u \le 2^{-253}$, both ensembles: $P_N(a) \ge 2(0.0004 - a^2)/(N+1)$ (cold large boxes) and $P_N(0.0199) \le (N+1) e^{-g N / 10^6}$ ($T \ge 360 g^2$, all $m$). | [FixedEvents.lean](Kondo/FixedEvents.lean#L20) |
| [`cube_fixed_u_crossing`](Challenge.lean#L918) | Last finite-box crossing of $P_m(0.0199)$ through $10^{-6}/(N_m+1)$ lies strictly in $((G_m)^2/160, 360 (G_m)^2)$ with equality and logarithmic exponent $2$ along joint $G_m \downarrow 0$, $m G_m \ge 2 \cdot 10^{21}$. | [FixedCrossing.lean](Kondo/FixedCrossing.lean#L19) |

#### E. Half-filling charge concentration and zero-field canonical / grand-canonical ensemble equivalence

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`cube_charge_window`](Challenge.lean#L926) | **Flagship charge-concentration theorem:** two-sided scaling $(d\sqrt{N})^{-1} \le p_0 \le A(T)/\sqrt{N}$ ($d = 8\sqrt{1 + 2T/u}$) and volume-independent conditioning $\Omega_{\mathrm{grand}}(w(M(f))) \le d A(T)\thinspace \Omega_{\mathrm{can}}(w(M(f)))$ for all $g \ge 0$, $u, T > 0$, $3g/4 + u/2 \le 1$. | [CubeChargeWindow.lean](Kondo/CubeChargeWindow.lean#L18) |
| [`cube_fixed_u_canonical`](Challenge.lean#L933) | Volume-independent exact canonical cold lower bounds on $\langle M^2 \rangle / N^2 \ge e$, $\chi_N / N^2 \ge e/(T + g/(4Ne))$, and $P_N(a) \ge 2(0.0004 - a^2)/C(u, T)$ ($`e = 0.0004/C(u,T)`$) for $0 < u \le 2^{-253}$. | [FixedCanonical.lean](Kondo/FixedCanonical.lean#L20) |
| [`cube_spin_comparison`](Challenge.lean#L941) | Reverse canonical-to-grand second-moment bound $\Omega_0(M(f)^2) \le C(u,T)(\Omega(M(f)^2) + \sum f_i^2)$ and bidirectional comparability without additive term for staggered spins and absolute correlation row sums ($u > 0$). | [CubeSpinComparison.lean](Kondo/CubeSpinComparison.lean#L18) |
| [`cube_fixed_u_canonical_high`](Challenge.lean#L946) | Logarithm-free canonical and grand hot bounds ($0 < u \le 2^{-131}$, $T \ge 2^{59} g^2$): row sums $\le 1024 C(u,T)$, $0 \le T \chi_N(f) \le \langle M(f)^2 \rangle \le 1024 C(u,T) \sum f_i^2$, $\chi_N(\eta) \ge N/(4(T+g))$, plus lower bounds for $g \le 2^{-128}$, $T \ge 2^{62} g^2$. | [FixedCanonicalHigh.lean](Kondo/FixedCanonicalHigh.lean#L20) |
| [`cube_spin_limits`](Challenge.lean#L954) | Volume-independent comparability of $\liminf/\limsup$ for $\langle M^2 \rangle / N^2$ and $T \chi_N / N^2$ across arbitrary ensemble sequences $c_m, d_m$ and identical positivity tests ($u > 0$, $3g/4 + u/2 \le 1$). | [CubeSpinLimits.lean](Kondo/CubeSpinLimits.lean#L18) |
| [`cube_fixed_u_canonical_neel`](Challenge.lean#L963) | **Flagship ensemble-equivalence theorem:** exact equality of canonical and grand lower/upper zero-field ordering sets, thresholds $g^2/160 \le T_- \le T_+ \le T_c(g,u) \le 2^{59} g^2$, and joint free-energy nonanalyticity at all positive boundary points ($0 < u \le 2^{-253}$). | [FixedCanonicalNeel.lean](Kondo/FixedCanonicalNeel.lean#L21) |
| [`cube_thermal_tails`](Challenge.lean#L975) | In either ensemble (even varying with $m$) at any $\theta_m \to T > 0$ ($g, u > 0$, $3g/4 + u/2 \le 1$), every local correlation limit has staggered tail equal to the subsequential limit of $\langle M^2 \rangle / N^2$, both extremal tails are attained, with cold lower and hot summability bounds. | [CubeThermalTails.lean](Kondo/CubeThermalTails.lean#L20) |
| [`cube_fixed_u_canonical_limit`](Challenge.lean#L985) | Weak-coupling $\Theta(g^2)$ scaling and logarithmic exponent $2$ for any threshold between the lower and upper zero-field susceptibility ordering endpoints for any ensemble choice $c(g, T, m)$ ($0 < u \le 2^{-253}$). | [FixedCanonicalLimit.lean](Kondo/FixedCanonicalLimit.lean#L20) |

### Parts 1–8: Adapted upstream Doniach-regime theorems (theorems 1–114)

The first 114 theorems in [`Challenge.lean`](Challenge.lean) are preserved
from [`takkyu2/kondo-qpt-lean`](https://github.com/takkyu2/kondo-qpt-lean)
(matching up to whitespace reformatting) with updated line anchors:

<details>
<summary>Expand full catalog of adapted theorems 1–114 (click to view)</summary>

#### 1. Model identities, ground-state existence, and strong-coupling budgets (1–10)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`exchange_split`](Challenge.lean#L85) | Local exchange identity $\mathbf{s}\cdot\mathbf{S} = \frac{1}{4}(1 - Q^2) - P$. | [Atom.lean](Kondo/Atom.lean#L56) |
| [`singlet_sandwich`](Challenge.lean#L87) | Singlet compression $P c_\sigma^\dagger c_\tau P = \frac{1}{2}\delta_{\sigma\tau} P$. | [Atom.lean](Kondo/Atom.lean#L81) |
| [`car`](Challenge.lean#L89) | Fermionic anticommutation $\lbrace c_{i\sigma}, c_{j\tau}\rbrace = 0$. | [CAR.lean](Kondo/CAR.lean#L126) |
| [`car_mixed`](Challenge.lean#L91) | Canonical anticommutation $\lbrace c_{i\sigma}, c_{j\tau}^\dagger\rbrace = \delta_{ij}\delta_{\sigma\tau}$. | [CAR.lean](Kondo/CAR.lean#L133) |
| [`plaquette`](Challenge.lean#L95) | Oriented plaquette hopping product equals $-1$ (flux $\pi$) on `Cube m`. | [Flux.lean](Kondo/Flux.lean#L130) |
| [`ground_exists`](Challenge.lean#L98) | Existence of a minimizing half-filled state on every finite box. | [Existence.lean](Kondo/Existence.lean#L70) |
| [`ground_budget`](Challenge.lean#L101) | Nonperturbative excitation budget $13g^2(q+\tau) + \frac{39}{2}guq \le 27z p$ ($g^2 \ge 27z$). | [Weight.lean](Kondo/Weight.lean#L40) |
| [`singlet_weight`](Challenge.lean#L105) | Uniform mean singlet lower bound $p \ge 13g^2/(13g^2+27z)$. | [Weight.lean](Kondo/Weight.lean#L55) |
| [`honey_strong`](Challenge.lean#L109) | Honeycomb singlet weight $\ge 13/14$ and energy density for $g \ge 9$, $u \ge 0$. | [Lattice.lean](Kondo/Lattice.lean#L42) |
| [`cube_strong`](Challenge.lean#L114) | $\pi$-flux cubic singlet weight $\ge 26/27$ and energy density for $g \ge 18$, $u \ge 0$. | [Lattice.lean](Kondo/Lattice.lean#L58) |

#### 2. Free resolvent bubble and cutoff exchange kernels (11–17)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`free_unit`](Challenge.lean#L128) | Invertibility of $i s + J$ for symmetric real $J$ and $s > 0$. | [Free.lean](Kondo/Free.lean#L59) |
| [`bubble_sign`](Challenge.lean#L129) | Exact bipartite sign $R_{ij}(s) R_{ji}(s) = -\eta_i\eta_j \lvert R_{ij}(s)\rvert^2$. | [Free.lean](Kondo/Free.lean#L110) |
| [`tail_integrable`](Challenge.lean#L131) | Integrability of $\lvert R_{ij}(s)\rvert^2$ on $(d, \infty)$ for $d > 0$. | [Cut.lean](Kondo/Cut.lean#L30) |
| [`cutoff_kernel`](Challenge.lean#L132) | Sign identity, nonnegativity, bond positivity, and column sum $\le 1/(\pi d)$ for `freeK`. | [Cut.lean](Kondo/Cut.lean#L114) |
| [`cutoff_spread`](Challenge.lean#L135) | Volume-uniform second spatial moment bound $z^2 / (3\pi d^3)$. | [Spread.lean](Kondo/Spread.lean#L115) |
| [`honey_edge_lower`](Challenge.lean#L137) | Nearest-neighbor lower bound `bubbleK ≥ 2/(405π)` on `Honey L` ($0 < d \le 3/2$). | [EdgeInt.lean](Kondo/EdgeInt.lean#L67) |
| [`cube_edge_lower`](Challenge.lean#L139) | Nearest-neighbor lower bound `bubbleK ≥ 1/(1620π)` on `Cube m` ($0 < d \le 3$). | [EdgeInt.lean](Kondo/EdgeInt.lean#L77) |

#### 3. Symmetries, strong-coupling singlet gaps, charge plateau, and correlation decay (18–32)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`half_iff`](Challenge.lean#L142) | Equivalence of $\omega(Q_{\mathrm{tot}}^2) = 0$ and the zero-charge sector. | [Sector.lean](Kondo/Sector.lean#L15) |
| [`charge_H`](Challenge.lean#L143) | Total electron charge conservation $[Q_{\mathrm{tot}}, H] = 0$. | [Spin.lean](Kondo/Spin.lean#L84) |
| [`plus_H`](Challenge.lean#L144) | Global $SU(2)$ spin raising symmetry $[S_{\mathrm{tot}}^+, H] = 0$. | [Spin.lean](Kondo/Spin.lean#L91) |
| [`total_su`](Challenge.lean#L145) | Global spin algebra $[S_{\mathrm{tot}}^+, S_{\mathrm{tot}}^-] = 2 S_{\mathrm{tot}}^z$. | [Spin.lean](Kondo/Spin.lean#L101) |
| [`f_sum`](Challenge.lean#L147) | Exact localized-spin double commutator $[M(f), [H, M(f)]] = \frac{g}{2}\sum_i f_i^2 (P_i - T_i^0)$. | [FSum.lean](Kondo/FSum.lean#L66) |
| [`finite_both`](Challenge.lean#L151) | Finite-volume insulator gap and magnetic variance bound ($9g^2 > 16(N+2)z$). | [Variance.lean](Kondo/Variance.lean#L66) |
| [`uniform_both`](Challenge.lean#L157) | Volume-independent insulator gap $d = g - 45Z$ for arbitrary hopping ($g \ge 155Z$). | [Coarse.lean](Kondo/Coarse.lean#L18) |
| [`honey_uniform`](Challenge.lean#L160) | Volume-independent honeycomb insulator ($d = g - 177/20$, $g \ge 9$, $u \ge 0$). | [Sharp.lean](Kondo/Sharp.lean#L18) |
| [`cube_uniform`](Challenge.lean#L161) | Volume-independent $\pi$-flux cubic insulator ($d = g - 177/10$, $g \ge 18$, $u \ge 0$). | [Sharp.lean](Kondo/Sharp.lean#L26) |
| [`honey_decay`](Challenge.lean#L172) | Honeycomb bulk spin-correlation $\ell^2$ summability and vanishing at infinity ($g \ge 9$). | [Sharp.lean](Kondo/Sharp.lean#L34) |
| [`cube_decay`](Challenge.lean#L174) | $\pi$-flux cubic bulk spin-correlation $\ell^2$ summability and vanishing at infinity ($g \ge 18$). | [Sharp.lean](Kondo/Sharp.lean#L39) |
| [`sectors_exist`](Challenge.lean#L175) | Existence of every integer charge sector $q = \pm k$ ($0 \le k \le \lvert V \rvert$). | [Doping.lean](Kondo/Doping.lean#L99) |
| [`charge_plateau`](Challenge.lean#L179) | Grand-canonical chemical-potential plateau $\lvert \mu \rvert < 3d/4 + u/2$ over all states. | [Plateau.lean](Kondo/Plateau.lean#L55) |
| [`honey_local`](Challenge.lean#L183) | Sitewise singlet weight $\ge 13/14$ and magnetic variance bound on honeycomb ($g \ge 9$). | [Pointwise.lean](Kondo/Pointwise.lean#L85) |
| [`cube_local`](Challenge.lean#L185) | Sitewise singlet weight $\ge 26/27$ and magnetic variance bound on $\pi$-flux cube ($g \ge 18$). | [Pointwise.lean](Kondo/Pointwise.lean#L93) |

#### 4. Finite-volume uniqueness, strict signs, bulk limits, and honeycomb blocks (33–39)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`bipartite_finite`](Challenge.lean#L191) | Global ground-state uniqueness, singlet symmetry, finite-volume gap, and strict bipartite spin signs ($g > 0$, $u \ge 0$). | [FinLaw.lean](Kondo/FinLaw.lean#L66) |
| [`honey_finite`](Challenge.lean#L193) | Specialization of `bipartite_finite` to `Honey L`. | [PathLaw.lean](Kondo/PathLaw.lean#L89) |
| [`cube_finite`](Challenge.lean#L194) | Specialization of `bipartite_finite` to `Cube m`. | [PathLaw.lean](Kondo/PathLaw.lean#L94) |
| [`honey_bulk`](Challenge.lean#L201) | Existence, positivity, translation invariance, and weak staggered signs of honeycomb bulk limits. | [Translations.lean](Kondo/Translations.lean#L44) |
| [`cube_bulk`](Challenge.lean#L204) | Existence, positivity, translation invariance, and weak staggered signs of cubic bulk limits. | [Translations.lean](Kondo/Translations.lean#L61) |
| [`honey_variance`](Challenge.lean#L214) | Convergence of honeycomb $R \times R$ staggered cell variance to its infimum $b \in [0, 1/4]$. | [CellLimit.lean](Kondo/CellLimit.lean#L44) |
| [`honey_block_decay`](Challenge.lean#L217) | Explicit $O(R^{-2})$ decay of honeycomb staggered cell variance for $g \ge 9$. | [BlockDecay.lean](Kondo/BlockDecay.lean#L17) |

#### 5. Interacting spin response, RKKY energy comparison, and short-time dynamics (40–69)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`Kforce_gram`](Challenge.lean#L226) | Local anticommutator Gram identity for $[c_\sigma, \mathbf{s}\cdot\mathbf{S}]$. | [DTen.lean](Kondo/DTen.lean#L42) |
| [`Kspin_gram`](Challenge.lean#L227) | Local anticommutator Gram identity for $[S^z c_\sigma, \mathbf{s}\cdot\mathbf{S}]$. | [DTen.lean](Kondo/DTen.lean#L47) |
| [`torque_gram`](Challenge.lean#L228) | Local Gram square of the spin torque $[S^z, \mathbf{s}\cdot\mathbf{S}]$. | [DTen.lean](Kondo/DTen.lean#L57) |
| [`short_time`](Challenge.lean#L229) | Exact linear short-time two-leg coefficient $\frac{g}{8} S_i^z - \frac{u}{4} s_i^z$. | [Slope.lean](Kondo/Slope.lean#L57) |
| [`sharp_cut_error`](Challenge.lean#L236) | Sharp Fermi-factor cutoff error bound for $0 \le T \le d/2$. | [ExactF.lean](Kondo/ExactF.lean#L45) |
| [`response_ground`](Challenge.lean#L254) | Interacting ground-state mixed correlation bound against the signed free bubble. | [MixedR.lean](Kondo/MixedR.lean#L78) |
| [`modes_exist`](Challenge.lean#L277) | Existence of an orthonormal real eigenbasis for $-J$. | [ModeTest.lean](Kondo/ModeTest.lean#L32) |
| [`direct_ground`](Challenge.lean#L278) | State-independent mixed-correlation, double-occupancy, and exchange bounds. | [ModeTest.lean](Kondo/ModeTest.lean#L49) |
| [`rkky_shift`](Challenge.lean#L303) | Coupling-path ground-energy comparison against $H_K^{\mathrm{RKKY}}$. | [ShiftLaw.lean](Kondo/ShiftLaw.lean#L20) |
| [`rkky_near`](Challenge.lean#L306) | RKKY excess bound for states within energy $q$ of the minimum. | [ShiftLaw.lean](Kondo/ShiftLaw.lean#L35) |
| [`rkky_ground`](Challenge.lean#L309) | RKKY excess bound for half-filled ground states on connected bipartite boxes. | [ShiftLaw.lean](Kondo/ShiftLaw.lean#L57) |
| [`rkky_comparison`](Challenge.lean#L313) | Unconditional fixed-cutoff finite-volume RKKY energy and excess comparison. | [RKKYComp.lean](Kondo/RKKYComp.lean#L19) |
| [`gibbs_bound`](Challenge.lean#L329) | Partition-function positivity, normalization, half-filling projection, and internal energy excess $\le N T \log 8$. | [EntropyQ.lean](Kondo/EntropyQ.lean#L35) |
| [`rkky_thermal`](Challenge.lean#L333) | Finite-temperature RKKY excess bound in both ensembles. | [ThermR.lean](Kondo/ThermR.lean#L17) |
| [`ground_moment`](Challenge.lean#L339) | Ground-state weighted off-site staggered moment lower bound relative to $\frac{1}{12}\mathrm{offMass}(K)$. | [MomentLaw.lean](Kondo/MomentLaw.lean#L19) |
| [`thermal_moment`](Challenge.lean#L343) | Finite-temperature weighted off-site staggered moment lower bound in both ensembles. | [MomentLaw.lean](Kondo/MomentLaw.lean#L32) |
| [`slab_recovery`](Challenge.lean#L357) | Operator-norm recovery of $s_i^z$ and $S_i^z$ from the split-interval slab insertion. | [SlabOperator.lean](Kondo/SlabOperator.lean#L32) |
| [`honey_time`](Challenge.lean#L364) | $g$-uniform ground-state spin-dynamics and slab bounds on honeycomb ($u = 0$). | [UnifSpin.lean](Kondo/UnifSpin.lean#L62) |
| [`cube_frequencies`](Challenge.lean#L366) | Box-uniform resolvent column bound $q^2(s) \le 4/3$ and `kernelNorm ≤ 7/6` on `Cube m`. | [CubeTime.lean](Kondo/CubeTime.lean#L20) |
| [`cube_time`](Challenge.lean#L367) | $g$-uniform ground-state spin-dynamics and slab bounds on `Cube m` ($u = 0$). | [CubeTime.lean](Kondo/CubeTime.lean#L24) |
| [`cube_grand_time`](Challenge.lean#L369) | Extension of `cube_time` to symmetric grand Gibbs states ($0 < T \le g/2$). | [CubeTime.lean](Kondo/CubeTime.lean#L33) |
| [`honey_grand_time`](Challenge.lean#L371) | Extension of `honey_time` to symmetric grand Gibbs states ($0 < T \le g/2$). | [CubeTime.lean](Kondo/CubeTime.lean#L42) |
| [`honey_frequencies`](Challenge.lean#L373) | Logarithmic resolvent column and kernel-norm bounds on honeycomb ($(L+3)s \ge 4000$). | [LogPoints.lean](Kondo/LogPoints.lean#L21) |
| [`cube_integrals`](Challenge.lean#L376) | Refined kernel norm ($\le 0.372$) and tail integral bounds on all `Cube m`. | [LogPoints.lean](Kondo/LogPoints.lean#L33) |
| [`band_integral`](Challenge.lean#L378) | Free-mode `bandLoss` bound from $q^2(s)$. | [LogPoints.lean](Kondo/LogPoints.lean#L43) |
| [`exchange_error_limit`](Challenge.lean#L386) | Vanishing of $E(g) = g \log^2(20/g) \to 0$ as $g \downarrow 0$. | [QComparison.lean](Kondo/QComparison.lean#L22) |
| [`honey_rkky`](Challenge.lean#L387) | Quantitative $u = 0$ RKKY energy and moment control on honeycomb ($0 < g \le 2^{-22}$). | [RKEstimate.lean](Kondo/RKEstimate.lean#L39) |
| [`cube_rkky`](Challenge.lean#L389) | Quantitative $u = 0$ RKKY energy and moment control on all `Cube m` ($0 < g \le 2^{-22}$). | [RKEstimate.lean](Kondo/RKEstimate.lean#L45) |
| [`honey_response`](Challenge.lean#L397) | Quantitative $u = 0$ mixed response, Dirichlet, and slab bounds on honeycomb. | [CrossLaw.lean](Kondo/CrossLaw.lean#L24) |
| [`cube_response`](Challenge.lean#L399) | Quantitative $u = 0$ mixed response, Dirichlet, and slab bounds on `Cube m`. | [CrossLaw.lean](Kondo/CrossLaw.lean#L34) |

#### 6. Reflection positivity, Gaussian domination, dimer bounds, and modal inequalities (70–86)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`mirror_kernel`](Challenge.lean#L400) | Positive semidefiniteness of the cross-mirror block $K(\ell_i, r_j)$ of `freeK`. | [MirrorK.lean](Kondo/MirrorK.lean#L41) |
| [`mirror_energy`](Challenge.lean#L405) | Single-cut reflection inequality for `bentSpin` ground energies. | [MirrorClaim.lean](Kondo/MirrorClaim.lean#L49) |
| [`mirror_rkky`](Challenge.lean#L409) | Combined kernel positivity and single-cut `bentSpin` reflection bound. | [ReflectKernel.lean](Kondo/ReflectKernel.lean#L46) |
| [`cube_gaussian`](Challenge.lean#L414) | Full Gaussian domination for `bentSpin` on every `Cube m`. | [CubeReflect.lean](Kondo/CubeReflect.lean#L61) |
| [`cube_measurement`](Challenge.lean#L427) | Multi-output Gaussian measurement inequality on `Cube m`. | [MeasureLaw.lean](Kondo/MeasureLaw.lean#L46) |
| [`cube_readout`](Challenge.lean#L431) | Physical Kondo ground-state and thermal Gaussian readout inequality on `Cube m`. | [MeasPhys.lean](Kondo/MeasPhys.lean#L14) |
| [`honey_gaussian`](Challenge.lean#L436) | Asymptotic Gaussian domination for `bentSpin` on large honeycomb tori. | [HoneyBend.lean](Kondo/HoneyBend.lean#L13) |
| [`honey_readout`](Challenge.lean#L438) | Physical honeycomb ground-state and thermal Gaussian readout inequality. | [HoneyRead.lean](Kondo/HoneyRead.lean#L14) |
| [`dimer_lower`](Challenge.lean#L444) | Dimer trial-state enhancement of the off-site weighted staggered moment. | [DimLower.lean](Kondo/DimLower.lean#L33) |
| [`honey_dimer`](Challenge.lean#L447) | Explicit honeycomb dimer excess $\ge 0.000037 N$ ($0 < g \le 2^{-22}$). | [DimResult.lean](Kondo/DimResult.lean#L15) |
| [`cube_dimer`](Challenge.lean#L451) | Explicit $\pi$-flux cubic dimer excess $\ge 0.000009 N$ ($0 < g \le 2^{-22}$). | [DimResult.lean](Kondo/DimResult.lean#L45) |
| [`honey_modes`](Challenge.lean#L474) | Spectral modal inequality `Readout.Modal` on large honeycomb tori. | [ModeFinal.lean](Kondo/ModeFinal.lean#L14) |
| [`cube_modes`](Challenge.lean#L476) | Spectral modal inequality `Readout.Modal` on every `Cube m`. | [ModeFinal.lean](Kondo/ModeFinal.lean#L24) |
| [`physical_wall`](Challenge.lean#L488) | Direct interacting-fermion reflection positivity for static spin fields. | [PhysWall.lean](Kondo/PhysWall.lean#L13) |
| [`slab_wall`](Challenge.lean#L495) | Symmetric two-time slab transfer family $P(v)$ obeying reflection positivity across all cuts. | [SlabWall.lean](Kondo/SlabWall.lean#L16) |
| [`cube_slab`](Challenge.lean#L511) | Full-torus Gaussian domination for $P(v)$ on every `Cube m`. | [CubeSlab.lean](Kondo/CubeSlab.lean#L54) |
| [`cube_mixed`](Challenge.lean#L516) | Zero-temperature interacting mixed infrared bound on `Cube m` ($3g/4 + u/2 \le 1$). | [CubeMixed.lean](Kondo/CubeMixed.lean#L57) |

#### 7. Zero-temperature honeycomb RKKY Néel order at $u = 0$ (87–96)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`honey_fields`](Challenge.lean#L522) | Static slab Gaussian bound for small potentials on large honeycomb tori. | [HoneyFields.lean](Kondo/HoneyFields.lean#L20) |
| [`honey_edges`](Challenge.lean#L528) | Static slab Gaussian bound for antisymmetric edge weights on large honeycomb tori. | [HoneyEdges.lean](Kondo/HoneyEdges.lean#L21) |
| [`honey_mixed`](Challenge.lean#L535) | Local interacting mixed infrared bound on large honeycomb tori. | [HoneyMixed.lean](Kondo/HoneyMixed.lean#L42) |
| [`honey_distance`](Challenge.lean#L538) | Equality of honeycomb cell variance limit and pointwise staggered tail $b$. | [HoneyDistance.lean](Kondo/HoneyDistance.lean#L15) |
| [`honey_transfer`](Challenge.lean#L543) | Continuity of the honeycomb staggered tail under pointwise bulk convergence. | [HoneyTransfer.lean](Kondo/HoneyTransfer.lean#L16) |
| [`honey_infrared`](Challenge.lean#L550) | Joint exchange-Laplacian / walk-eigenbasis infrared lower bound on honeycomb. | [HoneyInfrared.lean](Kondo/HoneyInfrared.lean#L15) |
| [`honey_kernel`](Challenge.lean#L568) | Tight numerical windows for honeycomb cutoff kernel masses and bond weight. | [HoneyKernel.lean](Kondo/HoneyKernel.lean#L16) |
| [`honey_dispersion`](Challenge.lean#L572) | Joint eigenbasis dispersion lower bounds and mode-cutoff inequality (walk power $54000$). | [HoneyDispersion.lean](Kondo/HoneyDispersion.lean#L15) |
| [`honey_price`](Challenge.lean#L581) | Numerical reduction $b \ge 0.0542 - 0.2892\thinspace N^{-1}\sum_i \mathrm{cost}(e_i/D)$ on honeycomb. | [HoneyPrice.lean](Kondo/HoneyPrice.lean#L17) |
| [`honey_neel`](Challenge.lean#L591) | Zero-temperature honeycomb RKKY Néel order $0.0026 \le b \le 1/4$ ($u = 0$, $0 < g \le 2^{-22}$). | [HoneyNeel.lean](Kondo/HoneyNeel.lean#L19) |

#### 8. Baseline $\pi$-flux cubic thermal bounds at $u = 0$ and $0 \le u \le g/8$ (97–114)

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`cube_thermal_mixed`](Challenge.lean#L600) | Finite-temperature symmetric grand-canonical mixed infrared bound on `Cube m`. | [CubeWarm.lean](Kondo/CubeWarm.lean#L18) |
| [`cube_thermal_sign`](Challenge.lean#L602) | Partition ratio $Z_{\mathrm{grand}} \le (N + 1) Z_{\mathrm{can}}$ and weak staggered signs ($T > 0$, $g, u \ge 0$). | [CubeSign.lean](Kondo/CubeSign.lean#L19) |
| [`cube_thermal_modes`](Challenge.lean#L604) | Positive-temperature modal spin inequality ($0 < g \le 2^{-22}$, $0 < T \le g/40$). | [CubeThermalModes.lean](Kondo/CubeThermalModes.lean#L21) |
| [`cube_exchange_window`](Challenge.lean#L609) | Tight numerical windows for the $\pi$-flux cubic cutoff kernel ($d \le 10^{-15}$), including a $1024$-site box. | [CubeExchange.lean](Kondo/CubeExchange.lean#L16) |
| [`cube_grand_order`](Challenge.lean#L613) | Zero-field grand squared staggered order $\ge 0.0004$ ($u = 0$, $0 < g \le 2^{-62}$, $0 < T \le g^2/160$). | [CubeGrandOrder.lean](Kondo/CubeGrandOrder.lean#L18) |
| [`cube_field_response`](Challenge.lean#L616) | Uniform finite-volume free-energy gain $\ge 0.00012 h$ per site in both ensembles ($u = 0$). | [CubeFieldResponse.lean](Kondo/CubeFieldResponse.lean#L19) |
| [`cube_spontaneous`](Challenge.lean#L624) | Bulk free-energy existence/ensemble equivalence, $m(g, u, T) \in [0, 1/2]$, and $m(g, 0, T) \ge 0.00012$. | [CubeSpontaneous.lean](Kondo/CubeSpontaneous.lean#L17) |
| [`cube_heat_bound`](Challenge.lean#L631) | Coarse high-temperature absence $m(g, u, T) = 0$ for $T \ge 512$ ($3g/4 + u/2 \le 1$). | [CubeHeatBound.lean](Kondo/CubeHeatBound.lean#L17) |
| [`free_thermal_wick`](Challenge.lean#L647) | Exact imaginary-time free-fermion covariance and ordered thermal Wick recursion. | [WickPhysical.lean](Kondo/WickPhysical.lean#L28) |
| [`occupation_bound`](Challenge.lean#L653) | Volume-independent bound for skew solutions of an equal-time perturbed Wick equation. | [WickPhysical.lean](Kondo/WickPhysical.lean#L50) |
| [`free_thermal_ordered`](Challenge.lean#L659) | Skew Wick functional agreeing with the free thermal trace on all ordered even words. | [WickOrderedAll.lean](Kondo/WickOrderedAll.lean#L53) |
| [`cube_thermal_scale`](Challenge.lean#L664) | High-temperature vanishing $m(g, 0, T) = 0$ for $T \ge 2^{84} g^2$ ($0 < g \le 1$). | [CubeThermalScale.lean](Kondo/CubeThermalScale.lean#L20) |
| [`cube_hubbard_order`](Challenge.lean#L666) | Persistence of $0.0004$ squared order and $m(g, u, T) \ge 0.00012$ for $0 \le u \le g/8$, $0 < g \le 2^{-72}$. | [RepOrder.lean](Kondo/RepOrder.lean#L21) |
| [`thermal_occupation_bound`](Challenge.lean#L670) | Mesh-, temperature-, and volume-uniform auxiliary-fermion moment bound on the imaginary-time grid. | [NoisePhysical.lean](Kondo/NoisePhysical.lean#L23) |
| [`cube_hubbard_scale`](Challenge.lean#L677) | Two-sided transition window $T_c(g, u) \in [g^2/160, 2^{84} g^2]$ for $\sqrt{u} \le g \le 2^{-72}$. | [QuartScale.lean](Kondo/QuartScale.lean#L20) |
| [`cube_hubbard_window`](Challenge.lean#L680) | Two-sided window $T_c(g, u) \in [g^2/160, 2^{59} g^2]$ on $8 u \le g \le 2^{-72}$ ($0 \le u \le 2^{-75}$). | [BridgeWindow.lean](Kondo/BridgeWindow.lean#L21) |
| [`cube_curie_bound`](Challenge.lean#L683) | High-temperature sitewise Curie bound $\lvert \langle S_i^z \rangle \rvert \le 256 b / T$, grand variance $\le 1024 N$, and $O(N \log N)$ bound ($u = 0$ or $u \le g/8$). | [SquareCurie.lean](Kondo/SquareCurie.lean#L22) |
| [`cube_thermal_sharp`](Challenge.lean#L691) | Sharp $u = 0$ upper threshold $T_c(g, 0) \in [g^2/160, 2^{51} g^2]$ ($0 < g \le 2^{-62}$). | [SquareCurie.lean](Kondo/SquareCurie.lean#L47) |

</details>

## Verification and reproduction

All 2,740 Lean source files, toolchain pins (`Lean 4.36.0`, `Mathlib v4.36.0`),
and [`comparator.json`](comparator.json) were verified in an isolated x86-64
Linux run (`16` vCPU, `32 GiB` cgroup limit) starting from an empty
`.lake/build` directory
([`docs/verification/clean-fixed156.log`](docs/verification/clean-fixed156.log),
[`docs/verification/parallel-fixed156.log`](docs/verification/parallel-fixed156.log)):

* **Full build, axiom, and declaration audit (`scripts/check.sh`):** built
  `Challenge` (156 expected `sorry` slot warnings only) and all 2,737
  `Solution` modules with 0 warnings; verified axioms for all 337 queried
  declarations (`propext`, `Classical.choice`, `Quot.sound` only); and audited
  all **21,078 kernel declarations** in `Solution` (17,136 theorems, 3,438
  definitions) plus all **181 named model declarations** (173 definitions in
  `comparator.json` plus 8 type abbreviations) via
  [`scripts/Interface.lean`](scripts/Interface.lean).
* **Dual-kernel Lake Comparator replay (`scripts/compare.sh`):** inside
  `bubblewrap`, both the pinned `con-ron` kernel (`--verified`, SHA-256
  `ef724495...`, accepting **84,168 exported declarations**) and Lean's
  default kernel independently accepted `Solution` (`Your solution is okay!`).
  Combined active elapsed time: `4,952 s` (`3,306 s` single-worker start +
  `1,646 s` 12-worker completion), peak cgroup RAM `16,884,117,504` bytes
  (`15.72 GiB`), single-process peak RSS `7.80 GiB`.

To check static metadata, source hygiene, module graph, and the SHA-256
manifest offline, and to reproduce the full Linux build and dual-kernel
comparison on a fresh checkout:

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
bash scripts/check.sh
CON_RON=/absolute/path/to/pinned/con-ron bash scripts/compare.sh
```

See [`docs/Verification.md`](docs/Verification.md) for complete SHA-256
fingerprints, Verso rendering checks, and platform notes, and
[`docs/Proof.md`](docs/Proof.md) for the mathematical roadmap across all
2,736 modules in `Kondo/`.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
