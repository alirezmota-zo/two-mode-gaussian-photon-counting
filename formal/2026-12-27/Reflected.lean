import PositiveType

/-! Reflected characteristic functions for the strict covariance obstruction. -/
noncomputable section
namespace PNRDistribution
open GaussianNoisePrivate Matrix
open scoped ComplexOrder

def reflected (χ : Quad → ℝ) : Quad → ℝ := fun x => χ (PT *ᵥ x)

theorem pt_symmetric : PT.transpose = PT := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PT]

theorem reflected_characteristic (V : Cov) :
    reflected (characteristic V) = characteristic (PT * V * PT) := by
  funext x
  simp only [characteristic,reflected,←mulVec_mulVec]
  rw [dotProduct_mulVec x PT,←mulVec_transpose,pt_symmetric]

theorem reflected_iff (V : Cov) (hs : V.transpose = V) :
    PositiveType (reflected (characteristic V)) ↔
      (hermMat (PT * V * PT)).PosSemidef := by
  rw [reflected_characteristic]
  apply gaussian_positive_type_iff
  rw [transpose_mul,transpose_mul,hs,pt_symmetric,Matrix.mul_assoc]

def TypeContrast (V W : Cov) : Prop :=
  PositiveType (characteristic V) ∧ PositiveType (characteristic W) ∧
  PositiveType (reflected (characteristic V)) ∧ ¬PositiveType (reflected (characteristic W))

theorem type_contrast {E : ℝ} {V W : Cov} (h : StrictPair E V W) :
    TypeContrast V W := by
  obtain ⟨hv,hw,hv',hw',hp,hn,_,_⟩ := h
  exact ⟨(gaussian_positive_type_iff V hv).mpr hv'.posSemidef,
    (gaussian_positive_type_iff W hw).mpr hw'.posSemidef,
    (reflected_iff V hv).mpr hp.posSemidef, fun h' => hn ((reflected_iff W hw).mp h')⟩

theorem positive_type_obstruction (E : ℝ) (hE : 4 < E) :
    ∃ V W : Cov, StrictPair E V W ∧ TypeContrast V W ∧
      (∀ u v, shifted V u v = shifted W u v) ∧
      ∀ ρ σ : Kernel, DiagonalLaw ρ → DiagonalLaw σ →
        WeylReadout ρ (characteristic V) → WeylReadout σ (characteristic W) →
          counts ρ = counts σ := by
  obtain ⟨V,W,h,he,hc⟩ := matrix_count_obstruction E hE
  exact ⟨V,W,h,type_contrast h,he,fun ρ σ hρ hσ hr hs =>
    hc ρ σ hρ hσ (physical_thermal_trace h.1 h.2.2.1 hr)
      (physical_thermal_trace h.2.1 h.2.2.2.1 hs)⟩

#print axioms pt_symmetric
#print axioms reflected_characteristic
#print axioms reflected_iff
#print axioms type_contrast
#print axioms positive_type_obstruction
end PNRDistribution
end
