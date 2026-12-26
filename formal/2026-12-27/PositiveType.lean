import EntryExp
import PNRPhysical

/-! Gaussian positive type in the phase-space normalization of PNRWeyl. -/
noncomputable section
namespace PNRDistribution
open GaussianNoisePrivate Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bil (A : Cov) (x y : Quad) : ℝ := x ⬝ᵥ A *ᵥ y

def twisted (χ : Quad → ℝ) (X : ι → Quad) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (χ (X j - X i) : ℂ) *
    Complex.exp (2 * Complex.I * (bil omega4 (X i) (X j) : ℂ))

def PositiveType (χ : Quad → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → Quad), (twisted χ X).PosSemidef

def vectors (X : ι → Quad) : Matrix (Fin 4) ι ℂ :=
  Matrix.of fun k i => (X i k : ℂ)

def mixed (A : Cov) (X : ι → Quad) : Matrix ι ι ℂ :=
  (2:ℝ) • ((vectors X)ᴴ * hermMat A * vectors X)

theorem sym_bil {A : Cov} (h : A.transpose = A) (x y : Quad) :
    bil A x y = bil A y x := by
  unfold bil
  rw [dotProduct_mulVec,dotProduct_comm,←mulVec_transpose,h]

theorem polarization {A : Cov} (h : A.transpose = A) (x y : Quad) :
    bil A (y-x) (y-x) = bil A x x + bil A y y - 2 * bil A x y := by
  have hs := sym_bil h y x
  unfold bil at hs ⊢
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hs]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem mixed_entry (A : Cov) (X : ι → Quad) (i j : ι) :
    mixed A X i j =
    2 * ((bil A (X i) (X j) : ℂ) + Complex.I * (bil omega4 (X i) (X j) : ℂ)) := by
  have ho : ∀ k l : Fin 4, (omega4 k l : ℂ) = ((omega4 k l : ℝ) : ℂ) := by
    intro k l; fin_cases k <;> fin_cases l <;> simp [omega4]
  unfold mixed
  rw [Matrix.mul_assoc]
  simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_ofNat, Matrix.mul_apply,
    vectors, conjTranspose_apply, of_apply, Complex.star_def, Complex.conj_ofReal, hermMat,
    bil, dotProduct, mulVec, Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [ho,add_mul,Finset.sum_add_distrib,mul_add,Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [mul_add]
  simp only [Finset.mul_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring


def radius (A : Cov) (X : ι → Quad) (i : ι) : ℝ := characteristic A (X i)

omit [Fintype ι] [DecidableEq ι] in
theorem twisted_entry (A : Cov) (h : A.transpose = A) (X : ι → Quad) (i j : ι) :
    twisted (characteristic A) X i j =
    (radius A X i:ℂ) * entryExp (mixed A X) i j * (radius A X j:ℂ) := by
  simp only [twisted,Matrix.of_apply,entryExp,mixed_entry,radius,characteristic,
    Complex.ofReal_exp,←Complex.exp_add]
  unfold bil at *
  apply congrArg Complex.exp
  have he := polarization h (X i) (X j)
  unfold bil at he
  rw [he]
  push_cast
  ring

theorem twist_iff (A : Cov) (h : A.transpose = A) (X : ι → Quad) :
    (twisted (characteristic A) X).PosSemidef ↔ (entryExp (mixed A X)).PosSemidef := by
  let d : ι → ℂ := fun i => ↑(radius A X i)
  have h0 : ∀ i, d i ≠ 0 := by
    intro i
    unfold d radius characteristic
    exact_mod_cast (Real.exp_pos (-(X i ⬝ᵥ A *ᵥ X i))).ne'
  have hs : ∀ i, star (d i) = d i := by intro i; simp [d]
  constructor
  · intro hp
    let e : ι → ℂ := fun i => (d i)⁻¹
    have eq : entryExp (mixed A X) =
        (diagonal e)ᴴ * twisted (characteristic A) X * diagonal e := by
      ext i j
      rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul,twisted_entry A h]
      change _ = star (e i) * (d i * _ * d j) * e j
      simp only [e,star_inv₀,hs]
      field_simp [h0 i,h0 j]
    rw [eq]
    exact hp.conjTranspose_mul_mul_same _
  · intro hp
    have eq : twisted (characteristic A) X =
        (diagonal d)ᴴ * entryExp (mixed A X) * diagonal d := by
      ext i j
      rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul,twisted_entry A h]
      simp [d]
    rw [eq]
    exact hp.conjTranspose_mul_mul_same _

theorem positive_type_of_matrix (A : Cov) (h : A.transpose = A)
    (hp : (hermMat A).PosSemidef) : PositiveType (characteristic A) := by
  intro κ _ _ X
  apply (twist_iff A h X).mpr
  apply positive_entryExp
  exact (hp.conjTranspose_mul_mul_same (vectors X)).smul (by norm_num : (0:ℝ) ≤ 2)


def axes (t : ℝ) : Option (Fin 4) → Quad
  | none => 0
  | some i => Pi.single i (Real.sqrt (t/2))

theorem axes_entry (A : Cov) (t : ℝ) (ht : 0 < t) (i j : Fin 4) :
    mixed A (axes t) (some i) (some j) = (t • hermMat A) i j := by
  have he : (Real.sqrt (t/2) : ℂ)^2 = (t:ℂ)/2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ t/2)
  rw [mixed_entry]
  have eval : ∀ B : Cov, bil B (axes t (some i)) (axes t (some j)) =
      Real.sqrt (t/2)^2 * B i j := by
    intro B
    simp only [bil,axes,single_dotProduct,mulVec,dotProduct_single]
    ring
  have ho : (omega4 i j : ℂ) = ((omega4 i j : ℝ) : ℂ) := by
    fin_cases i <;> fin_cases j <;> simp [omega4]
  rw [eval,eval,Matrix.smul_apply,Complex.real_smul,hermMat,ho]
  push_cast
  rw [he]
  ring

theorem matrix_of_positive_type (A : Cov) (h : A.transpose = A)
    (hp : PositiveType (characteristic A)) : (hermMat A).PosSemidef := by
  apply entryExp_converse
  intro t ht
  have hh := (twist_iff A h (axes t)).mp (hp _ _)
  have hrow : ∀ i, entryExp (mixed A (axes t)) none i = 1 := by
    intro i
    simp [entryExp,mixed_entry,axes,bil]
  have hcol : ∀ i, entryExp (mixed A (axes t)) i none = 1 := by
    intro i
    simp [entryExp,mixed_entry,axes,bil]
  have he : (entryExp (mixed A (axes t))).submatrix some some = entryExp (t • hermMat A) := by
    ext i j
    simp [entryExp,axes_entry A t ht]
  rw [←he]
  exact remove_origin _ hh hrow hcol

theorem gaussian_positive_type_iff (A : Cov) (h : A.transpose = A) :
    PositiveType (characteristic A) ↔ (hermMat A).PosSemidef :=
  ⟨matrix_of_positive_type A h,positive_type_of_matrix A h⟩

#print axioms sym_bil
#print axioms polarization
#print axioms mixed_entry
#print axioms twisted_entry
#print axioms twist_iff
#print axioms positive_type_of_matrix
#print axioms axes_entry
#print axioms matrix_of_positive_type
#print axioms gaussian_positive_type_iff
end PNRDistribution
end
