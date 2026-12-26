import PNRThermal
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two-mode phase-space evaluation

Coordinates are scaled so that α₁ and α₂ have squared moduli
2(x₀²+x₁²), 2(x₂²+x₃²). The real characteristic function of the vacuum
is exp(-xᵀx) and the Parseval prefactor is 4/π² in these variables.
The four-dimensional integral calculation specializes the proof of
GaussianLoops.precision_integral in the companion two-copy overlap project
(OpticalOverlap.lean). We keep this file usable independently.
-/

noncomputable section
namespace PNRDistribution
open Matrix MatrixOrder MeasureTheory

abbrev Quad := Fin 4 → ℝ
abbrev QMat := Matrix (Fin 4) (Fin 4) ℝ

def characteristic (A : QMat) (x : Quad) : ℝ := Real.exp (-(x ⬝ᵥ A *ᵥ x))

theorem characteristic_integral {A : QMat} (ha : A.PosDef) :
    (∫ x : Quad, characteristic A x) = Real.pi ^ 2 / Real.sqrt A.det := by
  obtain ⟨S, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hs
  have hd : A.det = S.det ^ 2 := by rw [hs, det_mul, det_transpose, sq]
  have hn : S.det ≠ 0 := by
    intro he
    have := ha.det_pos
    rw [hd, he] at this
    norm_num at this
  let g : ℝ → ℝ := fun u => Real.exp (-1 * u ^ 2)
  let f : Quad → ℝ := fun y => ∏ i, g (y i)
  have hf : Continuous f := by unfold f g; fun_prop
  have hi : (∫ y, f y) = Real.pi ^ 2 := by
    change (∫ y : Fin 4 → ℝ, ∏ i, g (y i)) = _
    rw [integral_fintype_prod_volume_eq_pow]
    simp only [g, integral_gaussian, div_one, Fintype.card_fin]
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have hx : characteristic A = fun x => f (Matrix.toLin' S x) := by
    funext x
    rw [characteristic, hs, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, toLin'_apply]
    simp only [f, g, dotProduct, ← Real.exp_sum, Finset.sum_neg_distrib,
      neg_mul, one_mul, sq]
  rw [hx, ← integral_map_of_stronglyMeasurable
    (Matrix.toLin' S).continuous_of_finiteDimensional.measurable hf.stronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), hi, smul_eq_mul, hd, Real.sqrt_sq_eq_abs,
    abs_inv, div_eq_mul_inv, mul_comm]

theorem gaussian_pairing {V W : QMat} (hV : V.PosSemidef) (hW : W.PosDef) :
    4 / Real.pi ^ 2 * (∫ x : Quad, characteristic V x * characteristic W x) =
      4 / Real.sqrt (V + W).det := by
  have he : (fun x => characteristic V x * characteristic W x) = characteristic (V + W) := by
    funext x
    rw [characteristic, characteristic, characteristic, ← Real.exp_add, add_mulVec,
      dotProduct_add, neg_add]
  rw [he, characteristic_integral (Matrix.PosDef.posSemidef_add hV hW)]
  have hpi := Real.pi_pos.ne'
  field_simp

def radialBlock (u v : ℝ) : QMat := Matrix.diagonal ![u, u, v, v]

theorem radial_positive {u v : ℝ} (hu : 1 < u) (hv : 1 < v) : (radialBlock u v).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> simp <;> linarith

def diagonalTransform (p : Pair → ℝ) (x : Quad) : ℝ :=
  ∑' k : Pair, p k * (numberWeyl k.1 (2 * (x 0 ^ 2 + x 1 ^ 2)) *
    numberWeyl k.2 (2 * (x 2 ^ 2 + x 3 ^ 2)))

theorem probe_gaussian {u v : ℝ} (hu : 1 < u) (hv : 1 < v) :
    diagonalTransform (counts (probe (ratio u) (ratio v))) = characteristic (radialBlock u v) := by
  funext x
  rw [diagonalTransform, (probe_transform hu hv _ _).tsum_eq, characteristic]
  congr 1
  simp [radialBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.diagonal]
  ring

def diagonalKernel (p : Pair → ℝ) (i j : Pair) : ℂ :=
  if i = j then ↑(p i) else 0

/-- Parseval's relation against arbitrary diagonal density kernels in the
number basis, with the displacement matrix element convention made explicit.
The physical realization of this relation is not assumed for arbitrary
kernels. It is a hypothesis on the particular source and characteristic. -/
def WeylReadout (ρ : Kernel) (χ : Quad → ℝ) : Prop :=
  ∀ p, Law p → TracePair ρ (diagonalKernel p)
    (4 / Real.pi ^ 2 * ∫ x : Quad, χ x * diagonalTransform p x)

theorem weyl_thermal_trace {V : QMat} {ρ : Kernel} (hV : V.PosSemidef)
    (h : WeylReadout ρ (characteristic V)) :
    ThermalTrace ρ (fun u v => (V + radialBlock u v).det) := by
  intro u v hu hv
  have hp := h _ (probe_law (ratio_mem hu) (ratio_mem hv)).law
  have hd : diagonalKernel (counts (probe (ratio u) (ratio v))) = probe (ratio u) (ratio v) := by
    funext i j
    simp [diagonalKernel, probe, counts]
  rw [hd, probe_gaussian hu hv, gaussian_pairing hV (radial_positive hu hv)] at hp
  exact hp

#print axioms characteristic_integral
#print axioms gaussian_pairing
#print axioms radial_positive
#print axioms probe_gaussian
#print axioms weyl_thermal_trace
end PNRDistribution
end
