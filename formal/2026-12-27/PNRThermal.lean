import PNRDistribution
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Thermal probes in the displacement convention

With t the squared modulus of the complex displacement, the one-mode
number-basis diagonal under consideration is exp(-t/2) L_n(t).
The infinite trace against geometric weights is proved here, including
absolute summability needed for exchanging the two series.
-/
noncomputable section
namespace PNRDistribution

def laguerre (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-t) ^ k / k.factorial

def numberWeyl (n : ℕ) (t : ℝ) : ℝ := Real.exp (-t / 2) * laguerre n t

/-- Column k in the expansion of the geometric average of L_n(-a). -/
def column (z a : ℝ) (k n : ℕ) : ℝ :=
  thermal z n * ((n.choose k : ℝ) * a ^ k / k.factorial)

theorem column_sum {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (a : ℝ) (k : ℕ) :
    HasSum (column z a k) ((a * z / (1 - z)) ^ k / k.factorial) := by
  have hnorm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hz.1]; exact hz.2
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne := (sub_pos.mpr hz.2).ne'
  have h := (hasSum_descFactorial_mul_geometric_of_norm_lt_one k hnorm).mul_right
    ((1 - z) * a ^ k / (k.factorial : ℝ) ^ 2)
  have he : (k.factorial : ℝ) * z ^ k / (1 - z) ^ (k + 1) *
      ((1 - z) * a ^ k / (k.factorial : ℝ) ^ 2) =
      (a * z / (1 - z)) ^ k / k.factorial := by
    rw [pow_succ, div_pow, mul_pow]
    field_simp
  rw [he] at h
  apply h.congr_fun
  intro n
  rw [column, thermal, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

theorem column_summable {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (a : ℝ) :
    Summable (Function.uncurry (column z a)) := by
  have hn : 0 ≤ Function.uncurry (column z |a|) := by
    intro x
    exact mul_nonneg (thermal_bound hz x.2).1 (by positivity)
  have hb : Summable (Function.uncurry (column z |a|)) := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun k => (column_sum hz |a| k).summable, ?_⟩
    change Summable (fun k => ∑' n, column z |a| k n)
    simp_rw [(column_sum hz |a| _).tsum_eq]
    exact (NormedSpace.expSeries_div_hasSum_exp (|a| * z / (1 - z))).summable
  apply Summable.of_norm
  have he : (fun x => ‖Function.uncurry (column z a) x‖) =
      Function.uncurry (column z |a|) := by
    funext x
    simp only [Real.norm_eq_abs, Function.uncurry, column, abs_mul, abs_div,
      abs_pow, abs_of_nonneg (thermal_bound hz x.2).1, Nat.abs_cast]
  rw [he]
  exact hb

theorem column_row (z t : ℝ) (n : ℕ) :
    (∑' k, column z (-t) k n) = thermal z n * laguerre n t := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)), laguerre, Finset.mul_sum]
  · rfl
  · intro k hk
    have hnk : n < k := Nat.lt_of_succ_le (Nat.le_of_not_gt (by simpa using hk))
    simp [column, Nat.choose_eq_zero_of_lt hnk]

theorem laguerre_sum {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    HasSum (fun n => thermal z n * laguerre n t) (Real.exp (-t * z / (1 - z))) := by
  have hs := column_summable hz (-t)
  have he : (∑' n, ∑' k, column z (-t) k n) = Real.exp (-t * z / (1 - z)) := by
    rw [hs.tsum_comm, Real.exp_eq_exp_ℝ]
    simp_rw [(column_sum hz (-t) _).tsum_eq]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  rw [← he]
  exact hs.prod_symm.prod.hasSum.congr_fun (fun n => (column_row z t n).symm)

theorem numberWeyl_sum {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    HasSum (fun n => thermal z n * numberWeyl n t) (Real.exp (-(scale z * t) / 2)) := by
  have h := (laguerre_sum hz t).mul_left (Real.exp (-t / 2))
  have he : -t / 2 + -t * z / (1 - z) = -(scale z * t) / 2 := by
    rw [scale]
    have hne := (sub_pos.mpr hz.2).ne'
    field_simp
    ring
  rw [← Real.exp_add, he] at h
  exact h.congr_fun (fun n => by rw [numberWeyl]; ring)

/-- The joint diagonal transform of the product probe, for every pair of
squared displacement radii. -/
theorem probe_transform {u v : ℝ} (hu : 1 < u) (hv : 1 < v) (s t : ℝ) :
    HasSum (fun k : Pair => counts (probe (ratio u) (ratio v)) k *
      (numberWeyl k.1 s * numberWeyl k.2 t)) (Real.exp (-(u * s + v * t) / 2)) := by
  have h₁ := numberWeyl_sum (ratio_mem hu) s
  have h₂ := numberWeyl_sum (ratio_mem hv) t
  have h := h₁.mul h₂ (summable_mul_of_summable_norm
    (f := fun n => thermal (ratio u) n * numberWeyl n s)
    (g := fun n => thermal (ratio v) n * numberWeyl n t)
    h₁.summable.norm h₂.summable.norm)
  rw [scale_ratio hu, scale_ratio hv, ← Real.exp_add,
    show -(u * s) / 2 + -(v * t) / 2 = -(u * s + v * t) / 2 by ring] at h
  exact h.congr_fun (fun k => by simp [counts, probe]; ring)

#print axioms column_sum
#print axioms column_summable
#print axioms column_row
#print axioms laguerre_sum
#print axioms numberWeyl_sum
#print axioms probe_transform

end PNRDistribution
end
