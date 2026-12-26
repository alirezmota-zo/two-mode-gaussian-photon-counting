import PNRNoGo
import PNRDistribution

/-!
# The archived strict matrix witnesses and complete counting

The unconditional statement produces a pair of matrices and a comparison for
all number-basis realizations obeying the single-state trace identities.
The second statement spells out the additional physical assumptions needed
for existence of such realizations. There is no hypothesis comparing two laws.
-/

noncomputable section
namespace PNRDistribution

open GaussianNoisePrivate Matrix
open scoped ComplexOrder

abbrev Cov := Matrix (Fin 4) (Fin 4) ℝ

def shiftBlock (u v : ℝ) : Cov :=
  localBlock (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (v • (1 : Matrix (Fin 2) (Fin 2) ℝ))

def shifted (V : Cov) (u v : ℝ) : ℝ := (V + shiftBlock u v).det

/-- The strict physicality, partial-transpose and trace conditions in the paper. -/
def StrictPair (E : ℝ) (V W : Cov) : Prop :=
  V.transpose = V ∧ W.transpose = W ∧ (hermMat V).PosDef ∧ (hermMat W).PosDef ∧
  (hermMat (PT * V * PT)).PosDef ∧ ¬(hermMat (PT * W * PT)).PosSemidef ∧
  V.trace ≤ E ∧ W.trace ≤ E

theorem matrix_count_obstruction (E : ℝ) (hE : 4 < E) :
    ∃ V W : Cov, StrictPair E V W ∧ (∀ u v, shifted V u v = shifted W u v) ∧
      ∀ ρ σ : Kernel, DiagonalLaw ρ → DiagonalLaw σ →
        ThermalTrace ρ (shifted V) → ThermalTrace σ (shifted W) → counts ρ = counts σ := by
  obtain ⟨V, W, hV, hW, hPV, hPW, hPTV, hPTW, hTV, hTW, he⟩ :=
    pnr_no_go_every_trace_cap E hE
  refine ⟨V, W, ⟨hV, hW, hPV, hPW, hPTV, hPTW, hTV, hTW⟩, he, ?_⟩
  intro ρ σ hρ hσ hD hF
  exact counts_eq_of_equal_shifts hρ hσ hD hF (fun u v _ _ => he u v)

/-- Explicit interface for interpreting centered Gaussian states in the number
basis. G V ρ means that ρ is the density kernel for a centered Gaussian of
covariance V. A physical instantiation of this interface is external. -/
structure GaussianDictionary (G : Cov → Kernel → Prop) : Prop where
  realize : ∀ V : Cov, V.transpose = V → (hermMat V).PosDef → ∃ ρ, G V ρ
  born : ∀ V ρ, G V ρ → DiagonalLaw ρ
  thermal_probe : ∀ u v : ℝ, 1 < u → 1 < v →
    G (shiftBlock u v) (probe (ratio u) (ratio v))
  overlap : ∀ V W ρ σ, G V ρ → G W σ → TracePair ρ σ (4 / Real.sqrt (V + W).det)

theorem GaussianDictionary.thermal_trace {G : Cov → Kernel → Prop}
    (h : GaussianDictionary G) {V : Cov} {ρ : Kernel} (hρ : G V ρ) :
    ThermalTrace ρ (shifted V) :=
  fun u v hu hv => h.overlap _ _ _ _ hρ (h.thermal_probe u v hu hv)

/-- Existence of a joint-law collision for each trace cap, relative to a
single physical dictionary and with both covariance witnesses retained. -/
theorem gaussian_count_obstruction {G : Cov → Kernel → Prop}
    (h : GaussianDictionary G) (E : ℝ) (hE : 4 < E) :
    ∃ (V W : Cov) (ρ σ : Kernel), StrictPair E V W ∧ G V ρ ∧ G W σ ∧
      Law (counts ρ) ∧ Law (counts σ) ∧ counts ρ = counts σ := by
  obtain ⟨V, W, hVW, _, hcnt⟩ := matrix_count_obstruction E hE
  obtain ⟨ρ, hρ⟩ := h.realize V hVW.1 hVW.2.2.1
  obtain ⟨σ, hσ⟩ := h.realize W hVW.2.1 hVW.2.2.2.1
  have hρ' := h.born V ρ hρ
  have hσ' := h.born W σ hσ
  exact ⟨V, W, ρ, σ, hVW, hρ, hσ, hρ'.law, hσ'.law,
    hcnt ρ σ hρ' hσ' (h.thermal_trace hρ) (h.thermal_trace hσ)⟩

#print axioms matrix_count_obstruction
#print axioms GaussianDictionary.thermal_trace
#print axioms gaussian_count_obstruction
end PNRDistribution
end
