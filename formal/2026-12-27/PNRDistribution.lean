import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recovering an infinite joint count law from scalar thermal overlaps

Companion to Gaussian-Extensions.tex, "Complete counting without squeezing can fail".
All sums are unordered real or complex series. The coefficient proof is elementary
and only uses measurements on the positive real open rectangle.
-/

noncomputable section

namespace PNRDistribution

abbrev Pair := ℕ × ℕ

/-- The diagonal probabilities of a normalized one-mode thermal probe. -/
def thermal (z : ℝ) (n : ℕ) : ℝ := (1 - z) * z ^ n

/-- Thermal covariance in the vacuum-I convention. -/
def scale (z : ℝ) : ℝ := (1 + z) / (1 - z)

def ratio (u : ℝ) : ℝ := (u - 1) / (u + 1)

theorem thermal_mass {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (thermal z) 1 := by
  have h := (hasSum_geometric_of_lt_one hz.1.le hz.2).mul_left (1 - z)
  rw [mul_inv_cancel₀ (sub_pos.mpr hz.2).ne'] at h
  exact h

theorem thermal_bound {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    thermal z n ∈ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ i, 0 ≤ thermal z i :=
    fun i => mul_nonneg (sub_pos.mpr hz.2).le (pow_nonneg hz.1.le i)
  refine ⟨h n, ?_⟩
  exact ((thermal_mass hz).summable.le_tsum n (fun i _ => h i)).trans_eq
    (thermal_mass hz).tsum_eq

theorem thermal_mean {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (n : ℝ) * thermal z n) (z / (1 - z)) := by
  have hnorm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hz.1]; exact hz.2
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - z)
  have hne := (sub_pos.mpr hz.2).ne'
  rw [show (1 - z) * (z / (1 - z) ^ 2) = z / (1 - z) by field_simp] at h
  exact h.congr_fun (fun _ => by unfold thermal; ring)

theorem thermal_scale {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    1 + 2 * (∑' n : ℕ, (n : ℝ) * thermal z n) = scale z := by
  rw [(thermal_mean hz).tsum_eq, scale]
  have hne := (sub_pos.mpr hz.2).ne'
  field_simp
  ring

theorem scale_gt_one {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 1 < scale z := by
  rw [scale, lt_div_iff₀ (sub_pos.mpr hz.2)]
  linarith [hz.1]

theorem ratio_scale {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : ratio (scale z) = z := by
  have hpos : 0 < scale z + 1 := by linarith [scale_gt_one hz]
  rw [ratio, div_eq_iff hpos.ne', scale]
  have hne := (sub_pos.mpr hz.2).ne'
  field_simp
  ring

/-- Normalized weighted series, kept in [0,1] under repeated use. -/
def mix (c : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n, c n * thermal z n

theorem mix_summable {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun n => c n * thermal z n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hc n).1 (thermal_bound hz n).1)
    (fun n => mul_le_of_le_one_left (thermal_bound hz n).1 (hc n).2)
    (thermal_mass hz).summable

theorem mix_bound {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : mix c z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (hc n).1 (thermal_bound hz n).1), ?_⟩
  exact ((mix_summable hc hz).tsum_le_tsum
    (fun n => mul_le_of_le_one_left (thermal_bound hz n).1 (hc n).2)
    (thermal_mass hz).summable).trans_eq (thermal_mass hz).tsum_eq

theorem mix_split {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    mix c z = c 0 * (1 - z) + z * mix (fun n => c (n + 1)) z := by
  rw [mix, (mix_summable hc hz).tsum_eq_zero_add, mix, ← tsum_mul_left]
  congr 1
  · simp [thermal]
  · exact tsum_congr (fun n => by simp only [thermal, pow_succ]; ring)

/-- Explicit error for extracting the constant term from a positive argument. -/
theorem mix_error {c : ℕ → ℝ} (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    c 0 - z ≤ mix c z ∧ mix c z ≤ c 0 + z := by
  rw [mix_split hc hz]
  have ht := mix_bound (fun n => hc (n + 1)) hz
  constructor
  · nlinarith only [mul_nonneg hz.1.le ht.1, mul_nonneg hz.1.le (sub_nonneg.mpr (hc 0).2)]
  · nlinarith only [mul_nonneg hz.1.le (hc 0).1, mul_nonneg hz.1.le (sub_nonneg.mpr ht.2)]

theorem mix_head_le {c d : ℕ → ℝ} (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ n, d n ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ z ∈ Set.Ioo (0 : ℝ) 1, mix c z = mix d z) : c 0 ≤ d 0 := by
  by_contra! h
  have hz : (c 0 - d 0) / 3 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [(hc 0).2, (hd 0).1]
  linarith only [h, (mix_error hc hz).1, he _ hz, (mix_error hd hz).2]

/-- Strip the constant term and divide the remaining series by the positive variable. -/
theorem mix_injective {c d : ℕ → ℝ} (hc : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ n, d n ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ z ∈ Set.Ioo (0 : ℝ) 1, mix c z = mix d z) : ∀ n, c n = d n := by
  intro n
  induction n generalizing c d with
  | zero => exact le_antisymm (mix_head_le hc hd he) (mix_head_le hd hc (fun z hz => (he z hz).symm))
  | succ n ih =>
    have h0 : c 0 = d 0 :=
      le_antisymm (mix_head_le hc hd he) (mix_head_le hd hc (fun z hz => (he z hz).symm))
    apply ih (c := fun k => c (k + 1)) (d := fun k => d (k + 1))
      (fun k => hc (k + 1)) (fun k => hd (k + 1))
    intro z hz
    have heq := he z hz
    rw [mix_split hc hz, mix_split hd hz, h0] at heq
    exact mul_left_cancel₀ hz.1.ne' (add_left_cancel heq)

/-- A genuine joint law. This includes normalization as an unordered sum on all pairs. -/
structure Law (p : Pair → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ p k
  mass : HasSum p 1

theorem Law.bound {p : Pair → ℝ} (hp : Law p) (k : Pair) : p k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hp.nonneg k, (hp.mass.summable.le_tsum k (fun j _ => hp.nonneg j)).trans_eq hp.mass.tsum_eq⟩

def pgf (p : Pair → ℝ) (z w : ℝ) : ℝ :=
  ∑' k : Pair, p k * (z ^ k.1 * w ^ k.2)

def response (p : Pair → ℝ) (z w : ℝ) : ℝ :=
  ∑' k : Pair, p k * (thermal z k.1 * thermal w k.2)

theorem Law.weighted {p : Pair → ℝ} (hp : Law p) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k : Pair => p k * (a k.1 * b k.2)) := by
  refine Summable.of_nonneg_of_le (fun k =>
    mul_nonneg (hp.nonneg k) (mul_nonneg (ha k.1).1 (hb k.2).1)) ?_ hp.mass.summable
  intro k
  exact mul_le_of_le_one_right (hp.nonneg k)
    ((mul_le_of_le_one_right (ha k.1).1 (hb k.2).2).trans (ha k.1).2)

theorem pgf_summable {p : Pair → ℝ} (hp : Law p)
    {z w : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : Pair => p k * (z ^ k.1 * w ^ k.2)) :=
  hp.weighted (a := fun n => z ^ n) (b := fun n => w ^ n)
    (fun n => ⟨pow_nonneg hz.1.le n, pow_le_one₀ hz.1.le hz.2.le⟩)
    (fun n => ⟨pow_nonneg hw.1.le n, pow_le_one₀ hw.1.le hw.2.le⟩)

theorem response_mix {p : Pair → ℝ} (hp : Law p)
    {z w : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    response p z w = mix (fun i => mix (fun j => p (i, j)) w) z := by
  rw [response, (hp.weighted (thermal_bound hz) (thermal_bound hw)).tsum_prod, mix]
  apply tsum_congr
  intro i
  rw [mix, ← tsum_mul_right]
  exact tsum_congr (fun j => by dsimp; ring)

theorem response_pgf (p : Pair → ℝ) (z w : ℝ) :
    response p z w = ((1 - z) * (1 - w)) * pgf p z w := by
  rw [response, pgf, ← tsum_mul_left]
  exact tsum_congr (fun k => by unfold thermal; ring)

/-- Equality of PGFs on the open real rectangle determines *every* atom. -/
theorem pgf_injective {p q : Pair → ℝ} (hp : Law p) (hq : Law q)
    (he : ∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1, pgf p z w = pgf q z w) :
    p = q := by
  funext k
  obtain ⟨i, j⟩ := k
  apply mix_injective (c := fun n => p (i, n)) (d := fun n => q (i, n))
    (fun n => hp.bound (i, n)) (fun n => hq.bound (i, n)) _ j
  intro w hw
  apply mix_injective (c := fun m => mix (fun n => p (m, n)) w)
    (d := fun m => mix (fun n => q (m, n)) w)
    (fun m => mix_bound (fun n => hp.bound (m, n)) hw)
    (fun m => mix_bound (fun n => hq.bound (m, n)) hw) _ i
  intro z hz
  rw [← response_mix hp hz hw, ← response_mix hq hz hw,
    response_pgf, response_pgf, he z hz w hw]

/-- What a thermal-overlap measurement at two physical covariance scales returns.
The overlap formula itself is a physical input. No generating-function identity
or comparison with a second state enters this hypothesis. -/
def ThermalData (p : Pair → ℝ) (D : ℝ → ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, 1 < u → 1 < v →
    response p (ratio u) (ratio v) = 4 / Real.sqrt (D u v)

/-- Manuscript PGF, with all scalar factors and summability included. -/
theorem pgf_hasSum {p : Pair → ℝ} {D : ℝ → ℝ → ℝ} (hp : Law p) (hD : ThermalData p D)
    {z w : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : Pair => p k * (z ^ k.1 * w ^ k.2))
      (4 / ((1 - z) * (1 - w) * Real.sqrt (D (scale z) (scale w)))) := by
  have hd := hD _ _ (scale_gt_one hz) (scale_gt_one hw)
  rw [ratio_scale hz, ratio_scale hw, response_pgf] at hd
  have hne := (mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hw.2)).ne'
  have h : pgf p z w = 4 / ((1 - z) * (1 - w) * Real.sqrt (D (scale z) (scale w))) := by
    rw [mul_comm ((1 - z) * (1 - w)), ← div_div, eq_div_iff hne, mul_comm]
    exact hd
  rw [← h]
  exact (pgf_summable hp hz hw).hasSum

/-- Only shifts strictly larger than the vacuum scale are needed. -/
theorem law_eq_of_equal_shifts {p q : Pair → ℝ} {D F : ℝ → ℝ → ℝ}
    (hp : Law p) (hq : Law q) (hD : ThermalData p D) (hF : ThermalData q F)
    (hs : ∀ u v : ℝ, 1 < u → 1 < v → D u v = F u v) : p = q := by
  apply pgf_injective hp hq
  intro z hz w hw
  rw [pgf, pgf, (pgf_hasSum hp hD hz hw).tsum_eq,
    (pgf_hasSum hq hF hz hw).tsum_eq, hs _ _ (scale_gt_one hz) (scale_gt_one hw)]

/-! ## Number-basis matrices and the trace pairing -/

/-- Matrix elements in the product number basis. Arbitrary kernels are allowed
here. Positive trace-class operator semantics are a separate physical input. -/
abbrev Kernel := Pair → Pair → ℂ

def counts (ρ : Kernel) (k : Pair) : ℝ := (ρ k k).re

structure DiagonalLaw (ρ : Kernel) : Prop where
  nonneg : ∀ k, 0 ≤ (ρ k k).re
  trace_one : HasSum (fun k => ρ k k) 1

theorem DiagonalLaw.law {ρ : Kernel} (hρ : DiagonalLaw ρ) : Law (counts ρ) :=
  ⟨hρ.nonneg, Complex.hasSum_re hρ.trace_one⟩

/-- Both the inner multiplication sums and the final trace must converge. -/
structure TracePair (ρ σ : Kernel) (r : ℝ) : Prop where
  rows : ∀ i, Summable (fun j => ρ i j * σ j i)
  value : HasSum (fun i => ∑' j, ρ i j * σ j i) (r : ℂ)

def probe (z w : ℝ) (i j : Pair) : ℂ :=
  if i = j then ↑(thermal z i.1 * thermal w i.2) else 0

theorem probe_law {z w : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ Set.Ioo (0 : ℝ) 1) : DiagonalLaw (probe z w) := by
  constructor
  · intro k
    simpa [probe] using mul_nonneg (thermal_bound hz k.1).1 (thermal_bound hw k.2).1
  · have h := (thermal_mass hz).mul (thermal_mass hw)
      ((thermal_mass hz).summable.mul_of_nonneg (thermal_mass hw).summable
        (fun i => (thermal_bound hz i).1) (fun i => (thermal_bound hw i).1))
    simpa [probe] using Complex.hasSum_ofReal.mpr h

theorem probe_pair {ρ : Kernel} {z w r : ℝ} (h : TracePair ρ (probe z w) r) :
    response (counts ρ) z w = r := by
  have hs := Complex.hasSum_re h.value
  have ht : HasSum (fun k : Pair => counts ρ k * (thermal z k.1 * thermal w k.2)) r := by
    apply hs.congr_fun
    intro k
    rw [tsum_eq_single k (fun j hj => by simp [probe, hj])]
    simp [probe, counts, Complex.mul_re]
  exact ht.tsum_eq

theorem ratio_mem {u : ℝ} (hu : 1 < u) : ratio u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : 0 < u + 1 := by linarith
  refine ⟨div_pos (sub_pos.mpr hu) hpos, ?_⟩
  rw [ratio, div_lt_iff₀ hpos]
  linarith

theorem scale_ratio {u : ℝ} (hu : 1 < u) : scale (ratio u) = u := by
  have hne := (sub_pos.mpr (ratio_mem hu).2).ne'
  rw [scale, div_eq_iff hne, ratio]
  have hpos : 0 < u + 1 := by linarith
  field_simp
  ring

/-- Every physical thermal covariance scale above 1 is attained by the
normalized geometric weights, using the vacuum-I number-to-variance rule. -/
theorem thermal_variance {u : ℝ} (hu : 1 < u) :
    1 + 2 * (∑' n : ℕ, (n : ℝ) * thermal (ratio u) n) = u :=
  (thermal_scale (ratio_mem hu)).trans (scale_ratio hu)

/-- The physical interface is a trace identity for a single Gaussian state
paired with product thermal probes. The formula here uses the covariance scale,
not a number-count generating function. -/
def ThermalTrace (ρ : Kernel) (D : ℝ → ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, 1 < u → 1 < v →
    TracePair ρ (probe (ratio u) (ratio v)) (4 / Real.sqrt (D u v))

theorem thermal_data {ρ : Kernel} {D : ℝ → ℝ → ℝ} (h : ThermalTrace ρ D) :
    ThermalData (counts ρ) D :=
  fun u v hu hv => probe_pair (h u v hu hv)

theorem counts_eq_of_equal_shifts {ρ σ : Kernel} {D F : ℝ → ℝ → ℝ}
    (hρ : DiagonalLaw ρ) (hσ : DiagonalLaw σ)
    (hD : ThermalTrace ρ D) (hF : ThermalTrace σ F)
    (hs : ∀ u v : ℝ, 1 < u → 1 < v → D u v = F u v) :
    counts ρ = counts σ :=
  law_eq_of_equal_shifts hρ.law hσ.law (thermal_data hD) (thermal_data hF) hs

/-- A common discrete readout channel can have arbitrary joint (correlated)
errors. The theorem proves convergence for each outcome and total mass one. -/
theorem common_readout {ι : Type*} {p q : Pair → ℝ} {D F : ℝ → ℝ → ℝ}
    (hp : Law p) (hq : Law q) (hD : ThermalData p D) (hF : ThermalData q F)
    (hs : ∀ u v : ℝ, 1 < u → 1 < v → D u v = F u v)
    (K : Pair → ι → ℝ) (hK : ∀ k x, 0 ≤ K k x) (hrow : ∀ k, HasSum (K k) 1) :
    ∃ r : ι → ℝ, (∀ x, 0 ≤ r x) ∧ HasSum r 1 ∧
      ∀ x, HasSum (fun k => p k * K k x) (r x) ∧ HasSum (fun k => q k * K k x) (r x) := by
  have he := law_eq_of_equal_shifts hp hq hD hF hs
  let f : Pair → ι → ℝ := fun k x => p k * K k x
  have hf : ∀ k, HasSum (f k) (p k) := by
    intro k
    simpa [f] using (hrow k).mul_left (p k)
  have hn : 0 ≤ Function.uncurry f := fun k => mul_nonneg (hp.nonneg k.1) (hK k.1 k.2)
  have hr : (fun k => ∑' x, f k x) = p := funext fun k => (hf k).tsum_eq
  have hsum : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun k => (hf k).summable, ?_⟩
    change Summable (fun k => ∑' x, f k x)
    rw [hr]
    exact hp.mass.summable
  refine ⟨fun x => ∑' k, f k x, fun x => tsum_nonneg (fun k => hn (k, x)), ?_, ?_⟩
  · have ht : (∑' x, ∑' k, f k x) = 1 := by
      rw [hsum.tsum_comm]
      exact (congrArg (fun a : Pair → ℝ => ∑' k, a k) hr).trans hp.mass.tsum_eq
    rw [← ht]
    exact hsum.prod_symm.prod.hasSum
  · intro x
    rw [← he]
    exact ⟨(hsum.prod_symm.prod_factor x).hasSum, (hsum.prod_symm.prod_factor x).hasSum⟩

/-- Simultaneous equality of mixed moments whenever a finite value exists.
Using HasSum avoids assigning a default value to a divergent series. -/
theorem mixed_moments {p q : Pair → ℝ} {D F : ℝ → ℝ → ℝ}
    (hp : Law p) (hq : Law q) (hD : ThermalData p D) (hF : ThermalData q F)
    (hs : ∀ u v : ℝ, 1 < u → 1 < v → D u v = F u v)
    (i j : ℕ) (a : ℝ) :
    HasSum (fun k : Pair => p k * ((k.1 : ℝ) ^ i * (k.2 : ℝ) ^ j)) a ↔
    HasSum (fun k : Pair => q k * ((k.1 : ℝ) ^ i * (k.2 : ℝ) ^ j)) a := by
  rw [law_eq_of_equal_shifts hp hq hD hF hs]

#print axioms thermal_mass
#print axioms thermal_bound
#print axioms thermal_mean
#print axioms thermal_scale
#print axioms scale_gt_one
#print axioms ratio_scale
#print axioms mix_summable
#print axioms mix_bound
#print axioms mix_split
#print axioms mix_error
#print axioms mix_head_le
#print axioms mix_injective
#print axioms Law.bound
#print axioms Law.weighted
#print axioms pgf_summable
#print axioms response_mix
#print axioms response_pgf
#print axioms pgf_injective
#print axioms pgf_hasSum
#print axioms law_eq_of_equal_shifts
#print axioms DiagonalLaw.law
#print axioms probe_law
#print axioms probe_pair
#print axioms ratio_mem
#print axioms scale_ratio
#print axioms thermal_variance
#print axioms thermal_data
#print axioms counts_eq_of_equal_shifts
#print axioms common_readout
#print axioms mixed_moments
end PNRDistribution
end
