module

public import Kondo.ShellBand
public import Kondo.NoiseSubtract

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D H C A B Z : Matrix I I ℝ}
  {s t dt β a b : ℝ}
variable {V : Type} [Fintype V]

def Biframe (dt : ℝ) (A : Matrix I I ℝ) (b : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V), Nonempty (Wick.Factor V (raw dt A) b)

omit [Fintype I] [DecidableEq I] in
theorem vector_sum (S : Finset I) (f : I → V → ℝ) :
    size (∑ i ∈ S, f i) ≤ ∑ i ∈ S, size (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [size]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (size_add _ _).trans (add_le_add le_rfl ih)

theorem vector_norm (h : schur A ≤ a) (h₀ : 0 ≤ b)
    {v : I → V → ℝ} (hv : ∀ j, size (v j) ≤ b) (i : I) :
    size (∑ j, A i j • v j) ≤ a*b := by
  refine (vector_sum _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((schur_row A i).trans h) h₀)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j _
  apply le_trans _ (mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) (nonneg _))
  simp [size_sq,mul_pow,Finset.mul_sum]

omit [DecidableEq I] in
theorem pushed (A B C : Matrix I I ℝ) (v : Wick.Factor V (raw dt B) b) (x y : I) :
    (∑ j, A x j • v.row j) ⬝ᵥ (∑ k, C k y • v.col k) = raw dt (A*B*C) x y := by
  simp only [sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    v.eq,raw,Matrix.mul_apply,Finset.sum_mul,Finset.sum_div]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem Biframe.push (h : Biframe dt B b) (ha : schur A ≤ a) (hc : schur C ≤ a) :
    Biframe dt (A*B*C) (a*b) := by
  obtain ⟨V,inst,⟨v⟩⟩ := h
  refine ⟨V,inst,⟨⟨(fun i => ∑ j, A i j • v.row j),
    (fun k => ∑ j, C j k • v.col j),mul_nonneg ((schur_pos A).trans ha) v.pos,
    pushed _ _ _ v,vector_norm ha v.pos v.rows,?_⟩⟩⟩
  exact vector_norm (show schur Cᵀ ≤ a by rwa [schur_sym]) v.pos v.cols

omit [Fintype I] [DecidableEq I]

theorem Biframe.mono (h : Biframe dt A a) (hle : a ≤ b) : Biframe dt A b := by
  obtain ⟨V,inst,⟨v⟩⟩ := h
  exact ⟨V,inst,⟨⟨v.row,v.col,v.pos.trans hle,v.eq,fun i => (v.rows i).trans hle,
    fun i => (v.cols i).trans hle⟩⟩⟩

theorem Biframe.sub (h : Biframe dt A a) (k : Biframe dt B b) :
    Biframe dt (A-B) (a+b) := by
  obtain ⟨V,inst,⟨v⟩⟩ := h
  obtain ⟨W,inst',⟨w⟩⟩ := k
  refine ⟨V ⊕ W,inferInstance,⟨⟨fun i => Sum.elim (v.row i) (fun j => -w.row i j),
    fun i => Sum.elim (v.col i) (w.col i),add_nonneg v.pos w.pos,?_,
    fun i => Noise.join_le (v.rows i) (by simpa [size] using w.rows i),
    fun i => Noise.join_le (v.cols i) (w.cols i)⟩⟩⟩
  intro i j
  have he : raw dt (A-B) i j = raw dt A i j - raw dt B i j := by simp [raw,sub_div]
  rw [he,← v.eq,← w.eq]
  simp [dotProduct,Fintype.sum_sum_type,sub_eq_add_neg]

end Mesh

end Kondo
