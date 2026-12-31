# Finite calibration tests and experimental feasibility

Prospective protocol, 28 December 2026. All rates below are analytic predictions or synthetic sensitivity calculations. No apparatus was accessed. Run `python experiment/probe.py` from this folder to reproduce `experiment/probe.log` with Python and NumPy. The script propagates amplitudes through individual rotations and cross-checks the resulting interference tomography against matrix multiplication. The exact seven-layer proof belongs to the circuit analysis, separate from this floating-point check.

## Choice of input in version 1.1

For the three-setting minimax test all three settings supply covering arcs in Theorem 5.3. The two nonreal settings are active for the attaining controller. At signed angles $\pm\tau$ choose the root $z=\exp(i\theta/2)$ with probability about 0.770598 and the other root otherwise. Replacing the negative angle by its representative in $[0,2\pi)$ interchanges the root indices. At $\pi$ use equal probabilities. Extra settings outside the covering prescription admit any fixed root probabilities, including at a zero weight. The controller must remain the same for all preparations and settings.

## What to test first

With one particle and two coherent arms, compare the probability at the difference output for the same odd input at two-cell Bloch phase $w=-1$. The physical walks stay fixed. Any lifted period-one hidden operation gives $1/4$. The elementary paired period-two circuit gives zero. At $w=i$ the same paired circuit gives $1/8$, its global maximum. This two-setting check distinguishes cancellation at one momentum from exact calibration. Neither a shift count nor a site-return probability gives this weighted, phase-referenced signal.

There are three distinct levels of evidence.

1. Reproduce the supplied transfer matrices and echoes. A programmed multiport with calibrated phases can address this level. Classical coherent fields give the same normalized first-order transfer function and are a useful pilot. They do not certify single-particle preparations or detection statistics.
2. Test the sharp obstruction for a certified class. At period two the three momenta in the manuscript suffice for arbitrary constant determinant. With determinant fixed to one a single active momentum suffices. For the optimal seven-layer circuit the ideal difference probability on *every* visible unit input at $w=\exp(\pm i\tau)$ is $(3-2\sqrt2)/4=0.0428932\ldots$. The spectral bound for an unknown allowed circuit concerns some input. Fitting a single state cannot exclude it. Comparing a finite list of controllers cannot establish a universal lower bound empirically.
3. Reconstruct worst-case losses with independently certified interpolation bounds or study scaling. This is much more demanding. The logarithm in the asymptotic law is outside the proposed experiment.

## Spatial circuit and lifting

Use a ring of $N=10$ cells with labels $v_j,h_j$, stored as $j,N+j$. In a qubit realization initialize all 20 qubits in their ground states, excite one $v_j$ with a single $X$, and read all 20 in the computational basis. In optics inject one photon and monitor all ports. Neither needs ancillary transport modes. A success is the unique excitation in $v_j$ after the echo. Use number resolution or independently bound unresolved multiple arrivals. Every attempt, including no detection, multiple excitations, wrong ports and flags for leakage, enters the denominator. Log failures by type where resolved.

For an ordered pair $(i,j)$ write $R(a,p)$ for the matrix
$$
\begin{pmatrix}\cos a&-\bar p\sin a\\p\sin a&\cos a\end{pmatrix},
\qquad |p|=1.
$$
Default $p=1$. Put $A=\arctan\sqrt r$, $B=\pi/2-A$, $D=\arctan r$. With $z$ denoting a forward shift, $U=CM_+$, $W=M_-C$. Chronological wiring for $W^*(I\oplus T)U$ is

|Layer|Pairs|Angle|Count|
|---|---|---:|---:|
|$M_+$|$v_j,h_{j+1}$|$-A$|10|
|$C$|$v_j,h_j$|$B$|10|
|$T_0$|$h_j,h_{j+1}$, even $j$|$D$|5|
|$T_1$|$h_j,h_{j+1}$, odd $j$, including $9\to0$|$D$|5|
|$M_-^*$|$v_j,h_{j-1}$|$A$|10|
|$C^*$|$v_j,h_j$|$-B$|10|

Thus 50 logical pair gates in six layers, plus preparation and readout. The uncoupled reference omits the middle 10 gates, with delay matching required. Matched inverse means replacing the final two layers by $C^*,M_+^*$ and omitting calibration. The depths assume every listed edge exists and disjoint edges run simultaneously. For serial adjacent routing, bring one mode to its partner by $d-1$ adjacent swaps, rotate and return by the inverse swaps. With laid-out port separation $d$ this uses $2d-1$ pair operations, at most 1,850 here. This loose bound counts ideal swaps as one and requires phase correction for exchange implementations. Native routed supports must be audited separately.

The visible and hidden columns after $U$ are $\sqrt r(e_j+e_{j+1})/(1+r)$ and $(e_j-r e_{j+1})/(1+r)$. After $W$ the visible column agrees and the hidden one reverses the displacement. Their overlap after a scalar hidden phase is $(2r+e^{i\phi})/(1+r)^2$. Rotating the hidden column on the stated bonds gives even overlap one and odd overlap $[2r+(1+2r^2)/(1+r^2)]/(1+r)^2$. Squaring gives

|$r$|Best scalar|Paired even|Paired odd|
|---|---:|---:|---:|
|1|9/16|1|49/64|
|1/2|64/81|1|1936/2025|

The second control has weight $|1-rz|/(1+r)\ge1/3$ and comparison $(1-r z^{-1})/(1-r z)$, rational with zero winding. It has no exact Laurent realization and its folded determinant is nonconstant at every fixed finite period, so the fixed-period infimum remains positive. The control demonstrates that echo improvement also occurs without nonzero winding. Even the paired zero at $w=-1$ persists. To distinguish mechanisms, scan excitation of the hidden arm with no recombination at $z=1$. The hidden fraction in arm A before splitting losses is zero versus $1/9$ (or half these per incident photon after splitting). This probes the dark zero directly.

For the lifting test require $q\mid N$, a known native gate list on exactly the marked modes, each gate supported in a specified short arc with unique relative integer coordinates, and $2R<N$ where $R$ sums the largest arc diameters over layers. Copy all gates with period $N$ to the line. Distinct translated copies stay disjoint within each layer. Projection modulo $N$ recovers the ring. A column has lifted support in $[-R,R]$ relative to its input, so distinct displacements never alias. Exact terminal commutation with translation by $q$ and visible identity on the ring therefore hold on the lift. The supplied paired controller has $R=2$, the whole echo $R=4$. An open ten-cell truncation dropping boundary bonds protects the two central columns 4 and 5 for this echo only. It cannot certify translation invariance globally. Seven nearest-neighbour controller layers need $N>14$ by this sufficient test, or $N>18$ including both walks.

Require the circuit manifest, ordered mode map, native support, phase settings, and calibrated complex transfer, including superpositions of visible and hidden labels. Check periodic entries and marked identity against the ideal circuit and charge deviations to the error budget. Approximate translation symmetry alone does not imply membership. A black box with only endpoint data is insufficient. Three attacks illustrate the distinction.

* Nine serial neighboring hidden swaps $(0,1),(1,2),\ldots,(8,9)$ and a hidden minus sign implement $-z^{-1}$ on the ring. Return is exactly one at $r=1$ in the log. This circulant controller fails the span test.
* $WU^*$ after $U$ also passes every return and fails visible marking. Test calibration alone on each visible basis vector with relative phase references.
* With spare rails, swap hidden and spare on site, then spare at $j$ with hidden at $j-1$. The hidden left shift and spare right shift compensate. Correct phases locally. Empty spares can return empty. Audit the mode inventory and probe spare inputs. Monitoring spare outputs only on visible trials misses this attack.

## Interferometer, readout and scale

Choose a programmable or explicitly wired eight-mode photonic circuit for the finite Bloch emulator. Keep a phase-stable common source and pilot reference, trim propagation delays and relative phase including vacuum phases. The arm is encoded by paths, with no additional control qubit. Ports 0 through 3 are $(v_0,v_1,h_0,h_1)$ in A, ports 4 through 7 the same in B. In chronological order use

1. Input 1 and $R(\pi/4)$ on $(1,5)$. For tomography prepare the appropriate superposition on $(0,1)$ first, then split both visible pairs $(0,4),(1,5)$.
2. Apply $R(-A,1)$ and $R(-A,w)$ to $(0,3),(1,2)$, and $R(B)$ to $(4,6),(5,7)$.
3. Apply $R(B)$ to $(0,2),(1,3)$, then $R(-A,\bar w)$ and $R(-A,1)$ to $(4,7),(5,6)$ in the same layer.
4. Alternate ordered hidden pairs $(2,3)$ with $p=1$ and $(3,2)$ with $p=w$, starting on $(2,3)$. Use $D,D$ for the paired circuit. For the optimum use the seven angles in the executable script, repeating the same parameters for each $w$.
5. Apply $R(-\pi/4)$ to all $(j,j+4)$ simultaneously. Count a unique particle in ports 4 through 7.

This needs 15 or 20 rotations in 6 or 11 logical layers for a basis probe, with up to two extra rotations and one extra layer for a superposition. The serial line construction gives 61 or 66 adjacent operations for the basis setting, plus at most eight for general preparation. These are constructive upper bounds with phase-correct swaps. A universal mesh can recompile the full unitary with different costs, losing direct evidence of the spatial decomposition. Only prescribed wrap phases may change with momentum. Reoptimizing the hidden matrix independently at each point invalidates the determinant test.

The ideal probability is $\|E_T(w)u\|^2/4$, with $E_T=(T+Z^*)(I-Z)/2$ for $r=1$. It is a coherent, phase-sensitive endpoint discrepancy. The hidden output equals the full one-step difference restricted to visible inputs. The full operator acting on arbitrary hidden inputs requires additional probes or the independent analytic proof. At period one the identity gives worst norm one and the $-1$ witness proves optimality. For the paired controller $E_T=(1-w^2)\left(\begin{smallmatrix}0&1\\0&\bar w\end{smallmatrix}\right)/4$, so its norm peaks at $1/\sqrt2$. The period-two optimum is $\rho=\sqrt2-1$. With $\tau=2\arcsin\sqrt\rho$ the manuscript proves exact minimax testing on $\{-1,e^{i\tau},e^{-i\tau}\}$ and minimality for arbitrary determinant. The target phase is fixed by the same gates at all three points. An ordinary periodic ring does not generally contain these exact momenta.

For $E(w)=\sum E_l w^l$ of verified block range $d$, define $L=\sum |l|\|E_l\|$ and $H=\sum\sqrt{2|l|}\|E_l\|$. Triangle inequalities give Lipschitz bound $L$ in angle. A mesh of $K\ge\max(1,\lceil\pi L/\epsilon\rceil)$ equally spaced points costs at most $\epsilon$ in norm. On a $qK$-cell ring use exact block plane waves $w^{-n}u/\sqrt K$, enlarging $K$ to meet lifting. On the line use the same normalized input on $M$ consecutive blocks with $M$ replacing $K$. Translating the truncated envelope changes its normed vector by at most $\sqrt{2|l|/M}$. Hence $M\ge\max(1,\lceil(H/\epsilon)^2\rceil)$ suffices for norm error $\epsilon$, also probability error at most $\epsilon$ since both norms are at most two. Leave $d$ guard blocks on each side. The crude $\|E_l\|\le2$ follows by Fourier inversion. At $q=2$ the paired example has $L=1,H=(2\sqrt2+2)/4$, giving $K=63,M=583$ for $\epsilon=.05$. These are sufficient sizes, not predictions of necessary resources.

General even $q$ with $b$ nearest-neighbor brickwork layers needs $4q$ modes, $1+6q+bq/2$ rotations and $b+4$ logical layers for a single basis input. General preparation adds at most $2q-2$ rotations. Tomography needs $q^2$ states per fibre using all basis pairs and their real and imaginary superpositions. Entrywise errors give squared-norm radius $(4+8\sqrt2(q-1))\delta$ at uniform probability precision $\delta$. At $q=4,b=12$, this is 16 modes, 49 rotations per basis trial and 16 preparations per fibre. At $q=8$ even the mode count rises to 32. No claim that twelve layers suffice for optimality follows.

## Device evidence and limits

[Taballione et al., Quantum 7, 1071 (2023)](https://quantum-journal.org/wp-content/uploads/2023/08/q-2023-08-01-1071.pdf) demonstrate a 20-mode programmable optical processor with 190 unit cells and mean fibre-to-fibre insertion loss $2.9\pm0.2$ dB. Their 97.4% Haar amplitude fidelity uses entry magnitudes and cannot certify our phases or worst-case error. A hypothetical $0.8$ input efficiency and $0.8$ detection efficiency with this loss suggest $0.33$ total transmission. We use $0.32$ as a design assumption. Neither the efficiency nor the stability of a specific implementation is established.

[Gong et al.](https://arxiv.org/abs/2102.02573) demonstrate quantum walks on a 62-qubit superconducting processor. The [Cirq phased iSWAP specification](https://quantumai.google/reference/python/cirq/PhasedISwapPowGate) gives the desired rotation in ordered $01,10$ coordinates with exponent $2a/\pi$ and its phase factor $f=i\bar p$. This describes a gate convention only. It guarantees neither connectivity nor arbitrary angles at calibrated precision. Qubits have a stronger claim to spatial gate certification on a suitable graph but require exchange calibrations, leakage checks and routing. The optical emulator is preferable for a first transfer-function test.

## Error accounting and stopping rule

For contractive layers with operator errors $\epsilon_j$ relative to ideal layers incorporating common attenuation, telescoping gives amplitude error at most $\sum\epsilon_j$. A raw probability bias bound is $2\sum\epsilon_j$ plus preparation trace distance, measurement effect error, false events and any separately unmodeled efficiency drift. Include phase-reference errors, coherent crosstalk and leakage. For general channels use the sum of half diamond distances. An assumed bias of .015 could allow .005 for preparation, readout and drift combined and .005 total operator error. This sufficient condition is demanding. Independently validate the full complex transfer versus a phase reference where possible. If error bounds are unavailable, report only observed contrasts.

The seeded sensitivity study pads both arms to common total transmission. It applies signed angle and phase offsets $a,-a/2$ in A and B pairs, a linear relative transmission gradient $\pm g$, additional loss $l$, common Gaussian arm phase with mean $b$ and standard deviation $s$, alternating neighboring parasitic rotations $x$, input flips $f$, port-group misassignment $h$, and false clicks with probability $h/10$ on missed events. The noisy model includes the second input splitter. All stress parameters are hypothetical, in radians or fractions. The log gives seeded samples and phase-averaged estimates from 5,478 trials per condition.

|Case|$(a,g,b,s,x,f,h,l)$|Scalar|Pair|Matched|Seven at active point|
|---|---|---:|---:|---:|---:|
|Ideal attenuated|all zero|.0800|0|0|.01373|
|Small|.005,.03,.02,.025,.002,.003,.001,.005|.0791|.0006|.0006|.01279|
|Asymmetric|.018,.12,.12,.08,.008,.01,.004,.03|.0777|.0056|.0051|.01124|
|Severe|.06,.22,.45,.24,.02,.03,.02,.10|.0838|.0431|.0396|.02884|
|Random arm phase|uniform, otherwise ideal|.1596|.1609|.1587|.1607|

For $m$ independent bounded means with fixed trials per setting use $n=\lceil\log(2m/\alpha)/(2t^2)\rceil$ for simultaneous sampling half-width $t$. Randomize settings in balanced batches and halt inference for unmodeled temporal correlations. The old five means at $t=.04,\alpha=.05$ require 1,656 each. At unit efficiency the smaller echo gap is $13/64$ and its midpoint $85/128$, allowing absolute bias strictly below .0615625 after sampling. One percent was a conditional choice. At .32 efficiency even zero bias would not permit that sampling radius.

For the new primary comparison preregister scalar rate above .04 and paired below .04, conditional on independent calibration and class checks. With .015 raw bias and $t=.02$ both expected labels survive on the simultaneous confidence event. At 95% this takes 10,956 attempts. For a joint screen spend .025 error probability on the primary pair (12,688 attempts) and .025 on twelve diagnostic means at $t=.01$ (412,020), totalling 424,708 before commissioning. Use matched arms, reversed pair signs, two scalar phases, paired $w=i$, randomized reference, two dark-input controls, blocked source, two single-arm transmissions and deliberate relative phase $\pi$ on matched arms. Their ideal intrinsic rates are respectively zero, .5, .25 twice, .125, .5, zero and $1/18$ per split input, zero, .5 twice for total throughput with one arm blocked, and one. Require observed diagnostic deviations from scaled predictions at most .025. Add independent classical transfer calibration, for example eight input columns at four reference phases per program, 448 exposures for fourteen programs per sweep, repeated before and after. Neither this allowance nor the diagnostic screen establishes the assumed bias bound by itself. Unbudgeted costs include source certification, tuning, detector characterization and failed stabilization runs.

If a diagnostic fails or the class is uncertified classify the run as inconclusive. Failure of the primary labels with all checks passed challenges the joint implementation and noise assumptions. Report raw means and intervals regardless. To reject equal or reversed ordering robustly also require observed gap exceeding twice the sum of sampling and bias radii. The threshold classification alone need not achieve this stronger confidence statement. No finite run refutes an analytic theorem independently of its assumptions.

The twelve-probe optimality test is substantially harder. Allow .002 intrinsic probability uncertainty, split equally between sampling and systematic error. At .32 transmission each raw allowance is .00032. A conservative simultaneous 95% sampling plan takes 30,145,440 per mean or 361,745,280 attempts before calibration. The squared-norm radius is about .03063. Thus the finite theorem offers a sharp benchmark but a precision demonstration needs better metrology. Prioritize the two-arm contrast and the classical phase-sensitive pilot.

## Recommended quantitative test after the contrast pilot

Theorem 5.3 permits a substantial simplification for the specific lower-bound question. It does not estimate an arbitrary circuit's full norm. It preserves the exact minimax benchmark by selecting the input ensemble before the candidate is tested.

1. Use the same seven-layer controller for all three settings $(\tau,-\tau,\pi)$, where $\tau=2\arcsin\sqrt{\sqrt2-1}$. On each trial draw $u=(1,\pm e^{-i\theta/2})^t/\sqrt2$. At the first two settings choose the plus sign with the exact weight in Theorem 5.3, approximately 0.77059805. At the third use 0.5. Select independently and privately. The device must be stationary and cannot adapt to the selection. Prepare on ports $(0,1)$ from port 0 with $R(\pi/4,\pm e^{-i\theta/2})$, and split both visible ports. Record the sign for diagnosis. Pool all trials per momentum with their natural randomized frequencies. A coherent sum of the two states is a different preparation.
2. Count the difference event on paths 4–7 exactly as above. Each shot uses 22 logical rotations in 12 layers, or up to 74 serial adjacent operations. Two input programs at each of three phases need six program checks. At the previous classical budget this adds 192 exposures per sweep and 384 for a before/after pair. The input switching and settling time is device dependent. Record it and reject detectable cross-setting memory. Gate parameter and preparation probability errors enter the bias budget, as do angular errors. For example a mixing-probability error of $\xi$ changes the conditional ideal rate by at most $|\xi|$.
3. The lower bound is the largest of the three expected probabilities being at least 0.04289322 in the ideal model. Seven layers achieve equality. Values on the first two settings coincide. Listed values are simulated or analytic for the fixed randomized probes.

| Controller | At either active point | At $\pi$ | Largest |
|---|---:|---:|---:|
| Identity | .10355339 | .25000000 | .25000000 |
| Two layers | .06066017 | 0 | .06066017 |
| Seven layers | .04289322 | .00005253 | .04289322 |

Use 60,000 attempts per mean, 180,000 total, independently of the pilot. With .32 common transmission a prospective seven-layer run gives expected counts rounding to 824, 824, 1. No counts have been collected. For each raw frequency $f$ invert $60000D_\mathrm{Bern}(f\Vert p)\le\log(120)$, using natural logs. The binomial moment-generating function $(1-p+p e^t)^n$ gives an exponential bound $e^{-nD}$ on each tail after minimization over the signed parameter $t$. Six tails give simultaneous coverage of at least .95. The projected active interval [.01231445,.01525566] is conditional on that rounded count. The interval width depends on data. These figures are for a lower-bound measurement with looser precision and binomial intervals, so the difference from 361.7 million trials cannot be attributed solely to the theorem.

For an independent raw absolute bias cap $b$, expand each raw interval $[l_i,u_i]$ to $[(l_i-b)_+,(u_i+b)\wedge1]$. Divide respectively by independently validated upper and lower transmissions and clip to [0,1]. Avoid counting a source of uncertainty twice. A common fixed .32 and $b=.0016$ are demanding design assumptions. Use the maxima of the lower and upper endpoints as an interval for the ideal three-mean maximum. A strict upper endpoint below the bound challenges the model. A lower endpoint above it rejects exact saturation by the offered controller. If the interval contains the prediction and lies within ±.012 of it, record agreement at that resolution. Otherwise report insufficient resolution. This forecast passes at the rounded counts under the assumed caps. Independent metrology needs its own failure allocation if the caps are statistical. Separate 95% analyses of pilot and quantitative run give no joint 95% claim.

This test requires a much tighter bias cap than the contrast pilot. In particular the asymmetric synthetic case suggests that even small phase and loss gradients could defeat it. Characterize each arm's complex transfer independently at both signs. A nominal transmission or a high mean fidelity alone is inadequate. No procurement, laboratory time, stability or single-particle source claim is implicit.

## Holding the excitation profile fixed while changing winding

A stronger control than varying $r$ in both original walks uses exactly the same $U_r$ in both comparisons. For $r=(1-\mu)/(1+\mu)$ the squared hidden response is
$\mu^2+(1-\mu^2)|1-z|^2/4$.
Compare the original rational $W_r$ with a second $W_\mathrm{shift}$ conjugate to $U_r$ by the marked frame $-z^{-1}$. Implement the second walk directly by rotating $(v_j,h_j)$ through $A$ followed by $(v_j,h_{j-1})$ through $-B$, using the wrap factors of the earlier protocol. Both schedules have two layers. No shift is implemented as a controller. At $z=1$ the original rational pair has an identical column while the second pair has opposite hidden amplitudes. With the identity controller the intrinsic difference rates are 0 versus $\mu^2$. For $r=1/2$ this gives 0 versus $1/9$ at identical illumination. Use $w=1$ and the even superposition across both sites to select $z=1$. At $r=1$ both rates vanish. The contrast-screen sampling radius .02 is insufficient for this additional control at .32 efficiency, where the expected gap is .03556. For a powered alternative with independent absolute bias .003 and sampling radius .005, take 101,504 attempts per mean at .025 family error. Require the observed gap to exceed .016 for a positive corrected lower bound. Keep this as a separate optional experiment. These supplied-circuit signals diagnose a mechanism and depend on the phase convention. They cannot establish an unknown winding from one momentum.

For the supplied $q=4$ six- and twelve-layer schedules the basis counts are 37 and 49 rotations respectively in 10 and 16 logical layers, with 16 modes. The chronological angle corresponding to an integer entry n in synthesis/period4.json is exactly 2 arctan(n/10^8). General period tomography and a scaling campaign are deferred.
