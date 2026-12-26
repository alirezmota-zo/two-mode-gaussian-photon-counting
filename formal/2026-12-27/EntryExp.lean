import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Finite positive kernels, entrywise exponentiation and a converse at zero. -/
noncomputable section
namespace PNRDistribution
open Matrix Filter Topology
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def entryExp (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => Complex.exp (A i j)
def constantOne (ι : Type) : Matrix ι ι ℂ := Matrix.of fun _ _ => 1

theorem positive_ones (ι : Type) [Fintype ι] : (constantOne ι).PosSemidef := by
  let B : Matrix Unit ι ℂ := Matrix.of fun _ _ => 1
  have eq : constantOne ι = Bᴴ * B := by
    ext i j
    simp [constantOne,B,Matrix.mul_apply]
  rw [eq]
  exact posSemidef_conjTranspose_mul_self B

omit [DecidableEq ι] in
theorem positive_entryExp (A : Matrix ι ι ℂ) (ha : A.PosSemidef) :
    (entryExp A).PosSemidef := by
  let C : ℕ → Matrix ι ι ℂ := fun k => Matrix.of fun i j => A i j ^ k
  have pc : ∀ k, (C k).PosSemidef := by
    intro k
    induction k with
    | zero =>
      simpa [constantOne,C] using positive_ones ι
    | succ k ih =>
      have e : C (k+1) = (C k).hadamard A := by
        ext i j
        simp [C,Matrix.hadamard_apply,pow_succ]
      rw [e]
      exact ih.hadamard ha
  let B := fun k : ℕ => ((k.factorial:ℝ)⁻¹) • C k
  have lim : Tendsto (fun t : Finset ℕ => ∑ k ∈ t, B k) atTop (𝓝 (entryExp A)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [entryExp,of_apply,Matrix.sum_apply,B,C,Matrix.smul_apply,Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (A i j)
  exact posSemidef_is_closed.mem_of_tendsto lim
    (Eventually.of_forall fun t => posSemidef_sum t (fun k _ =>
      (pc k).smul (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹)))


omit [Fintype ι] [DecidableEq ι] in
theorem entryExp_converse (A : Matrix ι ι ℂ)
    (h : ∀ t : ℝ, 0 < t → (entryExp (t • A) - constantOne ι).PosSemidef) :
    A.PosSemidef := by
  let B : ℝ → Matrix ι ι ℂ := fun t => t⁻¹ • (entryExp (t • A) - constantOne ι)
  have lim : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (t • A i j)) (A i j) 0 := by
      have hh := ((hasDerivAt_id' (0:ℝ)).smul_const (A i j)).cexp
      simpa using hh
    have hs := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
    simpa [B,entryExp,constantOne] using hs
  exact posSemidef_is_closed.mem_of_tendsto lim
    (eventually_mem_nhdsWithin.mono fun t ht =>
      (h t ht).smul (inv_nonneg.mpr (le_of_lt ht)))

theorem remove_origin (K : Matrix (Option ι) (Option ι) ℂ) (hk : K.PosSemidef)
    (hr : ∀ i, K none i = 1) (hc : ∀ i, K i none = 1) :
    (K.submatrix some some - constantOne ι).PosSemidef := by
  let D : Matrix (Option ι) ι ℂ := Matrix.of fun i j =>
    if i = none then -1 else if i = some j then 1 else 0
  have h1 : ∀ i j, (K * D) i j = K i (some j) - 1 := by
    intro i j
    simp [D,Matrix.mul_apply,Fintype.sum_option,hc,sub_eq_add_neg,add_comm]
  have h2 : Dᴴ * (K * D) = K.submatrix some some - constantOne ι := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_option]
    simp [D,constantOne,h1,hr]
  rw [←h2,←Matrix.mul_assoc]
  exact hk.conjTranspose_mul_mul_same D

#print axioms positive_ones
#print axioms positive_entryExp
#print axioms entryExp_converse
#print axioms remove_origin
end PNRDistribution
end
