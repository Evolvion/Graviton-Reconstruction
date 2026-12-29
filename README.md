# Reconstructing graviton relative entropy from the areas of spacelike balls

**Jan Vorel** · Paper II · [jan.vorel@evolvion.com](mailto:jan.vorel@evolvion.com) · 30 December 2026

[Paper PDF](Graviton-Reconstruction.pdf) · [Supplement PDF](Graviton-Reconstruction-Supplement.pdf) · [Interactive guide](index.html) · [Annotated paper](letter.html) · [Lean explorer](lean.html) · [LaTeX source](paper/article.tex)

**How accurately can finite, noisy area readings recover graviton relative entropy?** The target is the relative entropy of one coherent state in a finite diamond. Each reading is the quadratic area deficit of a stationary spacelike ball at fixed volume, or its leading small-ball coefficient.

[Theorem 7](letter.html#th-noisy) gives a four-dimensional sampling protocol. Use 17 generic observer velocities or the [26 spread velocities](letter.html#sub-sample) at each of at most $N$ events on spacelike patches. Assume a uniform bound on the curvature and its first two derivatives near the target base and a positive gap from zero and Petrov type N on that base.

| Readings | Absolute error in normalized entropy |
|---|---|
| Leading coefficients with error at most $\epsilon$ | $O(N^{-2/3}+\epsilon)$ |
| Finite-radius deficits with error at most $\sigma$ and radius ratio $\rho$ | $O(N^{-2/3}+\rho^2+\sigma/\rho^6)$ |
| The same probes with $\rho=\sigma^{1/8}$ | $O(N^{-2/3}+\sigma^{1/4})$ |

For $C^{2J}$ fields and $J$ prescribed radii per velocity, [extrapolation](letter.html#eq-multi-radius) gives the sharp grid rate $N^{-2J/3}+\sigma^{J/(J+3)}$ at the specified scales. In particular two radii give a $\sigma^{2/5}$ noise term with four bounded derivatives.

**Four readings at one radius.** For a known wave axis and reference tide $\eta$, [Theorem 9](letter.html#th-one-radius) gives $O(N^{-2}+(\sigma/\eta)^{1/2})$ with two bounded derivatives. A natural cubic spline and [two corrections](letter.html#eq-second-correction) reduce the averaging bias in the entropy to sixth order. All measurement centers lie in the target interval. The estimator uses $\rho=(\sigma/\eta)^{1/12}$.

**Can a different radius do better?** [Theorem 10](letter.html#th-radius-limit) gives a sharp noise exponent for these four fixed observers. For a profile bound $M_0>1$ and sufficiently small $\nu=\sigma/\eta>0$, optimizing the common radius gives

$$
c\sqrt{\nu}\ \le\ \inf_{0<\rho\le\rho_0}\mathcal R^{(4)}_{N,\rho}
\ \le\ C(N^{-2}+\sqrt{\nu}).
$$

The radius is fixed before sampling. The [lower bound](letter.html#eq-radius-floor) holds even with access to every admissible center. Two [circular waves](letter.html#eq-invisible-pair) can agree in every individual area and differ in entropy at order $\rho^6$. At small radii a second pair makes the error from noisy deficits grow as $\nu/\rho^6$ until it saturates. This argument uses the observers' common transverse speed. The sampling rate for smaller budgets and the effect of several radii or other speeds remain open.

Two parallel sampling slices also suffice for the weaker [bound](letter.html#eq-parallel) $O(N^{-1/3}+\sqrt{\epsilon})$ on leading data.

The [normalization](letter.html#eq-probe-units) uses the **target** radius for finite deficits. [Proposition 8](letter.html#prop-resolution) proves matching lower bounds for the first and last rows of the table on the specified grids when the bounds admit a neighborhood of the constant example. General optimal placement remains open. [Try the finite-probe experiment](index.html#finite-sampling) for a known axis and reference field.

In four dimensions, **17 is the sharp generic threshold** under [Theorem 3](letter.html#th-finite). Almost every choice of 17 velocities works for every field in the class, using the same velocities throughout the region. Every set of 15 and almost every set of 16 fail for some pair of constant non-null fields. Whether an exceptional set of 16 suffices remains open.

The count of 17 gives no uniform conditioning over choices of velocities. For noisy data we recommend the spread set of 26. In the [two-patch experiment](letter.html#sub-trial) at 31,250 events, the [largest first-order response](letter.html#eq-constant-gain) of the recovered entropy fell from 405.78 to 7.368, a factor of about 55. Each velocity has its own constant error across both patches. This comparison concerns one synthetic field. [Event-dependent examples](letter.html#eq-trial-noise), [finite-radius tests](letter.html#eq-trial-finite) and the [linear fit alone](letter.html#eq-gains) are reported separately.

**Paper I and Paper II ask different questions.** Paper I, *Graviton Relative Entropy and the Reconstruction of Gravitational Self-Interaction* (`Graviton-Dynamics`), varies known waves to identify the quadratic source. Here we impose Einstein vacuum through that order, hold one coherent state fixed and infer its entropy. Each treatment includes the four-dimensional comparison it uses.

## Read the paper

Open [index.html](index.html) with the directory intact. The guide, article and proofs work offline. The reader uses native MathML. Select a passage to see an explanation, follow a PDF or proof link, or make a private note.

| Question | Result | Where to check |
|---|---|---|
| What can one time slice miss? | Even all velocities everywhere on the base can miss the exchange of two opposite wave frequencies. Both waves are non-null. | [Equation (37)](letter.html#eq-one-slice) |
| How does measurement noise enter? | The spatial divergence constraint recovers the phase in a weak norm. The entropy can be evaluated without differentiating noisy curvature. | [Section 5.2](letter.html#sub-patch-proof) · [Lean estimate](lean.html#Sampling) |
| What can four readings recover? | For a known constant tidal component and axis, the two differences measure a complex profile averaged over the probe. Its entropy is a double integral. | [Section 5.4](letter.html#sub-profiles) · [Synthetic test](letter.html#eq-profile-trial) |
| What can one rest frame miss? | At positive entropy the worst-case relative error is $1/7$ in four dimensions and $(D-2)/(D+2)$ above four. | [Theorem 2](letter.html#th-ambiguity) · [Tilt a laboratory](index.html#tilt) |
| How can small balls give a finite answer? | The area quartic gives the Bel–Robinson tensor. The vacuum equations constrain its phase, and a common phase preserves the entropy. | [Theorem 3](letter.html#th-finite) · [Spinor calculation](lean.html#Spinor) |
| Why can 16 fail? | Wang and Xu’s phase retrieval bound applied to 15 differences supplies a difference of two Hermitian products. The argument excludes rank one generically and matches the extra scalar. | [Equation (19)](letter.html#eq-blind) · [Exact minor](letter.html#app-certificates) |
| Is there an explicit reconstruction? | For an affine field, 26 specified velocities at nine events give the exact normalized entropy $616/15$. The central term alone gives $36$. | [Section 3.2](letter.html#sub-worked) · [Vary the field](index.html#recovery) |
| What happens for null radiation? | Leading data can hide polarization rotation. For analytic plane waves one additional area coefficient per event fixes the profile up to phase and conjugation. | [Proposition 4](letter.html#prop-twist) · [Vary the frequency](index.html#null) |
| What changes on a curved wavefront? | Two prescribed frames can fail. For outgoing waves from an inertial worldline, three independent frames always suffice. For fixed leading data almost every second frame works. | [Proposition 5](letter.html#prop-curved) · [Change the speed](index.html#spherical) |
| What carries over to higher dimensions? | In five dimensions an open set of Weyl tensors is identifiable up to sign. Full derivative rank in dimensions five through nine gives local information. | [Proposition 11](letter.html#prop-five) · [Table I](letter.html#tab-rank) |
| Which sector changes the area bound? | Only tensor harmonics can make the deficit smaller than the entropy. The sharp ratio interval in five dimensions is $[4/7,10/7]$. | [Theorem 1](letter.html#th-dimension) · [Signed gap](letter.html#eq-gap) |
| Does changing the state help? | Along vacuum modular flow the quadratic area deficit tends to the conserved entropy. This experiment needs a family of related states. | [Proposition S2](letter.html#prop-orbit) · [Compare the limits](index.html#orbit) |

The results concern coherent free gravitons around Minkowski space and stationary balls at fixed proper volume. [Theorem 3](letter.html#th-finite) treats exact recovery throughout a region. The finite affine example also gives an exact answer, while the general finite-grid result bounds the error. The [near-radiation bound](letter.html#eq-near-null-risk) explains why the stability estimates need a gap. [Table III](letter.html#tab-inputs) compares the data requirements.

## Reproduce the calculations

Use Python 3.10 or later from the repository root with assertions enabled.

```sh
python3 -B verify.py
```

This command uses only the standard library. The seven standard-library programs are grouped by the part of the argument they test.

| Program | Calculation |
|---|---|
| [reconstruction.py](checks/reconstruction.py) | The 16-observer minor modulo 101, rational interpolation, held-out velocities, error amplification, the 234-sample inversion, plane-wave coefficients and the spherical-wave calculation |
| [profiles.py](checks/profiles.py) | 121 exact monomial pairings from the angular modes, the averaging kernel, the one-slice ambiguity, reference calibration, two- and three-radius extrapolation, exact fourth-order cancellation, spline checks and noisy cubic and quartic examples |
| [dimensions.py](checks/dimensions.py) | Integer determinants in five dimensions and rank witnesses modulo 101 in dimensions five through nine |
| [observers.py](checks/observers.py) | Endpoint and boost identities through dimension 64 and explicit Lorentz changes of frame in dimensions four through six |
| [radial.py](checks/radial.py) | Six radial identities on 3,375 pairs of powers |
| [null.py](checks/null.py) | Angular integration, exact area coefficients, the finite-radius data of Figure 1 and rational bounds separating the two waves of Theorem 10 |
| [detector.py](checks/detector.py) | Modular decay, Gaussian binning efficiencies and the crossings in supplemental Figure S1 |

The [four-reading decoder](checks/profiles.py) takes an array of rows in angular order $0,\pi/4,\pi/2,3\pi/4$, a known reference amplitude and the probe radius ratio. Use `recover_profile` to obtain complex values at uniform points including both endpoints of $[-1,1]$. For finite probes `twice_corrected_entropy(values, eta, rho, sigma)` returns the first and second corrections on the same spline. The last argument bounds the absolute error of each deficit. The direct and first-order procedures with linear interpolation remain available as `profile_entropy` and `corrected_entropy`. The forward data are synthetic.

The separate [two-patch numerical trial](checks/trial.py) requires NumPy. It has been tested with 2.2.6 on Linux and 2.3.5 on macOS.

```sh
python3 -B -m checks.trial
```

It selects planes from the two center readings, samples each selected cube, projects the phase gradient with a Neumann solve, transfers the curvature by Fourier evolution and aligns the phases on the overlap. It checks the analytic target, four event counts and a refinement of the final quadrature. It differentiates the reconstruction for constant offsets, tests both signs of the maximizing direction, and compares one and two finite radii using the larger absolute change over two opposite sign patterns. It also integrates the individual area readings of both wave pairs in Theorem 10 in all four probe frames. At low frequencies the reference normalization uses the rational area series in [null.py](checks/null.py). The independent integration must agree within $5\times10^{-11}$. Theorem 7 proves an estimate for continuum operations after sampling. The discrete implementation is a numerical test.

[Appendix F](letter.html#app-samples) gives the interpolation basis, the exact minor and the computational scope. The finite test sets and numerical integrations support the analytic derivations.

## Replay the Lean proofs

With Git and elan installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
python3 -B replay.py -j 3
```

The [proof guide](lean/README.md) lists the hypotheses behind **53 named theorems and lemmas**, including helper lemmas. The clean replay checks all 234 declarations in seven source modules and their umbrella import. It audits transitive axioms and uses Lean’s kernel to replay the project.

The [analytic plane-wave proof](lean/GravitonReconstruction/PlaneWave.lean) starts at the two measured functions and extends the profile relation across zeros. Other modules cover the rank-one ambiguity, spinor kernel, sign test, comparison for summable modes, fixed-frame minimax estimate and boost averages. [Sampling](lean/GravitonReconstruction/Sampling.lean) checks the abstract weak phase estimate, noisy decision bounds, the sum of cubed intervals, the error in a difference of readings and the algebra of two-radius extrapolation and both one-radius corrections under the analytic remainder bounds. For Theorem 10 it checks the amplitude normalization, compactness argument and square-root inequality under the analytic hypotheses. It also checks the constant-error gain formula given the derivative weights. The gravitational reduction, the sharp velocity count, the full finite-data argument and the spherical example are in the paper.

## Build the paper and readers

Run these commands from the repository root.

| Task | Command | Requirements |
|---|---|---|
| Build both two-column REVTeX PDFs from the included vector figures | `python3 -B build.py` | Tectonic. Add `--offline` once the resources are cached. |
| Compare both PDFs with a clean build | `python3 -B build.py --offline --check` | Same Tectonic version and cached resources |
| Refresh both vector figures from the formulas | `python3 -B paper/figures.py` | ReportLab 4.4.10. Rebuild both PDFs afterwards. |
| Regenerate the offline readers and figure previews | `python3 -B guide/generate.py` | Cached Tectonic resources, Pandoc and Poppler’s `pdftoppm`. Add `--check` for a byte comparison. |

The article source starts at [paper/article.tex](paper/article.tex) and the [supplement](paper/supplement.tex) uses the same [bibliography](paper/refs.bib). The build imports the article labels into the supplement in a temporary directory. Byte comparisons depend on tool versions, fonts and platform.

## Citation and acknowledgments

Use [BibTeX](CITATION.bib) for the paper and [CITATION.cff](CITATION.cff) for the companion files. Record the Git revision when referring to a specific calculation.

The reader and replay software adapt Jan Vorel’s earlier paper repositories, including [Hawking Radiation](https://github.com/Evolvion/Hawking-Radiation) and [Faster Modes](https://github.com/Evolvion/Faster-Modes). The [included MIT notice](LICENSE-Tools.txt) covers the reused software. The paper, its LaTeX source and the PDF are outside that software license.
