# Thermal probes and equal joint count laws

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For every trace cap E > 4 the algebraic construction provides a strict covariance pair. For kernels satisfying the stated diagonal law and Weyl readout, the thermal transform, determinant integral and generating-function uniqueness give equality of the entire joint count law.

## Scope

The existence of physical kernels with that readout, the displacement and Parseval dictionary, and the interpretation of the matrix inequalities as PPT and NPT of physical states are external inputs. The archived dependency ThreeProbeDomain uses Lean's default automatic implicit real parameter M. All five added files disable automatic implicit variables.

The local archive contains the 68 unchanged Lean dependencies from the manuscript package. Extract it in this directory before building.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 48 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
unzip -n Dependencies.zip
for m in GenericMatrixNeighborhood SchurPPTCrossing LorentzBoostAlgebra BlockAlgebra LorentzConditional LorentzTwoProbe NoiseAlgebra InvariantRecovery PolynomialShearPath BoundaryDet4 BoundaryKernel BoundaryProbeMap SparseKernel UniversalProbeMap StencilDerivative BoundaryDerivative BoundaryJacobian BoundaryIFT PolynomialRankPath GeneralBoundaryDerivative PolynomialRankBridge PolynomialCovariancePath EnergyRankBridge WhitenedPathExistence RootStability SharpFamily PhysicalBridge BoundaryPhysical LocalSymplectic CovarianceFidelity BoundaryPrincipal PathCongruence EnergyFunctional PPTLocalSide TransportedPPTNeighborhood PhysicalNeighborhood NormalizedCrossing UniversalNormalizedLower MeasurementFidelity ThreeProbeData ModulusStability StabilityArithmetic StableExpressions StableNorm DoubleRecoveryStability ThreeProbeStableQ SingleRecovery InvariantStability MarginalBound ThreeProbeDomain DomainInvariants ParamCoverage ProbabilityStability RawPhysical ActualInvariantStability ActualHolderBridge LorentzPPTActual LorentzBase LorentzBaseExists LorentzNeighborhood LorentzCrossing UnwhitenFidelity LorentzSteeringFidelity LorentzNormalizedNoGo PNRAlgebra PNRParameters PNRLeadingMinors PNRNoGo PNRDistribution PNRThermal PNRWeyl PNRWitness PNRPhysical
do
  implicit=false
  if [ "$m" = ThreeProbeDomain ]; then implicit=true; fi
  lean -j1 -DautoImplicit="$implicit" -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v PNRPhysical
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
