import PNRWitness
import PNRWeyl

/-!
# Strict covariance witnesses with an explicit Weyl-pairing interface

No determinant overlap or thermal identity is taken as an input here.
Physical realization, the number-basis readout, and the displacement
Parseval formula remain hypotheses.
-/

noncomputable section
namespace PNRDistribution
open GaussianNoisePrivate Matrix
open scoped ComplexOrder

theorem shiftBlock_eq (u v : ℝ) : shiftBlock u v = radialBlock u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shiftBlock, localBlock, radialBlock, Matrix.diagonal, Matrix.one_apply]

theorem physical_semidefinite {V : Cov} (hV : V.transpose = V)
    (hp : (hermMat V).PosDef) : V.PosSemidef := by
  have hv := covOf_coords V hV
  have h := real_cov_psd (covarianceCoords V) (by rw [hv]; exact hp.posSemidef)
  rwa [hv] at h

theorem physical_thermal_trace {V : Cov} {ρ : Kernel} (hV : V.transpose = V)
    (hp : (hermMat V).PosDef) (hρ : WeylReadout ρ (characteristic V)) :
    ThermalTrace ρ (shifted V) := by
  have h := weyl_thermal_trace (physical_semidefinite hV hp) hρ
  intro u v hu hv
  rw [shifted, shiftBlock_eq]
  exact h u v hu hv

/-- The hypothesis is an individual-state realization theorem, with its
number-basis and phase-space properties. It is independent of E, the
constructed examples, mixed moments and thermal probes. -/
theorem obstruction_from_weyl
    (h : ∀ V : Cov, V.transpose = V → (hermMat V).PosDef →
      ∃ ρ, DiagonalLaw ρ ∧ WeylReadout ρ (characteristic V))
    (E : ℝ) (hE : 4 < E) :
    ∃ (V W : Cov) (ρ σ : Kernel), StrictPair E V W ∧
      WeylReadout ρ (characteristic V) ∧ WeylReadout σ (characteristic W) ∧
      Law (counts ρ) ∧ Law (counts σ) ∧ counts ρ = counts σ := by
  obtain ⟨V, W, hVW, _, hcnt⟩ := matrix_count_obstruction E hE
  obtain ⟨ρ, hρ, hr⟩ := h V hVW.1 hVW.2.2.1
  obtain ⟨σ, hσ, hs⟩ := h W hVW.2.1 hVW.2.2.2.1
  exact ⟨V, W, ρ, σ, hVW, hr, hs, hρ.law, hσ.law,
    hcnt ρ σ hρ hσ (physical_thermal_trace hVW.1 hVW.2.2.1 hr)
      (physical_thermal_trace hVW.2.1 hVW.2.2.2.1 hs)⟩

#print axioms shiftBlock_eq
#print axioms physical_semidefinite
#print axioms physical_thermal_trace
#print axioms obstruction_from_weyl
end PNRDistribution
end
