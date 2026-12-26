# Thermal probes and equal joint count laws

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For every trace cap E > 4 the algebraic construction provides a strict covariance pair. For kernels satisfying the stated diagonal law and Weyl readout, the thermal transform, determinant integral and generating-function uniqueness give equality of the entire joint count law.

## Positive type and partial reflection

The phase-space test specializes [Lami, Sabapathy and Winter, Definition 1, Eq. (10)](https://arxiv.org/pdf/1806.11042#page=5) and [Appendix A.1, Lemma 15](https://arxiv.org/pdf/1806.11042#page=23). Take ξ = 2x and use the manuscript’s skew matrix Ω. Write χ(x) = exp(−xᵀVx). For every finite list of real four-vectors, require the matrix with entries χ(xⱼ − xᵢ) exp(2i xᵢᵀΩxⱼ) to be positive semidefinite. Reversing the difference leaves this centered Gaussian unchanged. For real symmetric V, the condition V + iΩ ≥ 0 is equivalent by complex conjugation to the opposite sign in the cited lemma.

* `EntryExp` proves positivity of the entrywise exponential of a positive semidefinite matrix by the Schur product theorem. The converse step removes a constant matrix of ones using a point at the origin, then takes the derivative at zero.
* `PositiveType` proves both directions of `gaussian_positive_type_iff`. Diagonal rescaling reduces the test to an exponential Gram matrix. For necessity, the origin and four scaled coordinate vectors suffice as the scale tends to zero.
* `Reflected` uses the second-momentum reflection of [Simon, pp. 2–3, Eqs. (8)–(9)](https://arxiv.org/pdf/quant-ph/9909044#page=2), with the manuscript’s covariance normalization. For every E > 4, `positive_type_obstruction` supplies two strict covariance witnesses. Both characteristic functions pass the test. After reflection one passes and one fails. Their shifted determinants agree. Equality of their full count laws follows for any kernels realizing the specified diagonal law and Weyl readout.

This proof concerns positive type of characteristic functions. It leaves the representation by density operators, the identification of reflected functions with operator partial transposes, and the number-basis Parseval formula as separate steps.

## Scope

The existence of physical kernels with that readout, the displacement and Parseval dictionary, and the interpretation of the matrix inequalities as PPT and NPT of physical states are external inputs. The archived dependency ThreeProbeDomain uses Lean's default automatic implicit real parameter M. All eight added files disable automatic implicit variables.

The local archive contains the 68 unchanged Lean dependencies from the manuscript package. Extract it in this directory before building.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 66 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
unzip -n Dependencies.zip
for m in GenericMatrixNeighborhood SchurPPTCrossing LorentzBoostAlgebra BlockAlgebra LorentzConditional LorentzTwoProbe NoiseAlgebra InvariantRecovery PolynomialShearPath BoundaryDet4 BoundaryKernel BoundaryProbeMap SparseKernel UniversalProbeMap StencilDerivative BoundaryDerivative BoundaryJacobian BoundaryIFT PolynomialRankPath GeneralBoundaryDerivative PolynomialRankBridge PolynomialCovariancePath EnergyRankBridge WhitenedPathExistence RootStability SharpFamily PhysicalBridge BoundaryPhysical LocalSymplectic CovarianceFidelity BoundaryPrincipal PathCongruence EnergyFunctional PPTLocalSide TransportedPPTNeighborhood PhysicalNeighborhood NormalizedCrossing UniversalNormalizedLower MeasurementFidelity ThreeProbeData ModulusStability StabilityArithmetic StableExpressions StableNorm DoubleRecoveryStability ThreeProbeStableQ SingleRecovery InvariantStability MarginalBound ThreeProbeDomain DomainInvariants ParamCoverage ProbabilityStability RawPhysical ActualInvariantStability ActualHolderBridge LorentzPPTActual LorentzBase LorentzBaseExists LorentzNeighborhood LorentzCrossing UnwhitenFidelity LorentzSteeringFidelity LorentzNormalizedNoGo PNRAlgebra PNRParameters PNRLeadingMinors PNRNoGo PNRDistribution PNRThermal PNRWeyl PNRWitness PNRPhysical EntryExp PositiveType Reflected
do
  implicit=false
  if [ "$m" = ThreeProbeDomain ]; then implicit=true; fi
  lean -j1 -DautoImplicit="$implicit" -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v Reflected
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
