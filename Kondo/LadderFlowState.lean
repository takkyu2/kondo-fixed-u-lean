module

public import Kondo.LadderFlowPass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}
variable [Fintype I]
variable {F : ℝ → Matrix I I ℝ} {δ : ℝ}

def sourceSize (δ s : ℝ) := (δ/2^78)*cubicScale s

theorem size_amp (δ : ℝ) (s : ℝ) :
    sourceSize δ s = δ/2^78*s^2*amp s*Real.sqrt (Real.sqrt s) := by
  rw [sourceSize,cubicScale]
  ring

theorem amp_le_one (hs : 0 < s) (hu : s ≤ 1) : amp s ≤ 1 := by
  simpa [amp] using amp_mono hs hu

theorem size_le (hd : 0 < δ) (hs : 0 < s) (hu : s ≤ 1) :
    sourceSize δ s ≤ δ*s*amp s := by
  rw [size_amp _ s]
  have he : Real.sqrt (Real.sqrt s) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hu)
  have ha := amp_pos hs
  rw [show δ / 2^78 * s^2 * amp s * Real.sqrt (Real.sqrt s) =
    (δ*s*amp s)*(s * Real.sqrt (Real.sqrt s) / 2^78) by ring]
  exact mul_le_of_le_one_right (by positivity) (by
    linarith only [(mul_le_of_le_one_right hs.le he).trans hu])

structure Level (V : I → Poly I M) (d : I → I → ℝ) (q δ s : ℝ) : Prop where
  hd : Travel d
  pos : 0 < δ
  small : δ ≤ 1/2^29
  scale : 0 < s
  unit : s ≤ 1
  account : 0 < q
  odd : ∀ i, InSector 1 (V i)
  many : Localized (rest V) d (q*s) (highPrice s) (sourceSize δ s)
  one : Lines (cables V) d (q*s) ((3/2)*δ*s)

omit [Fintype I] in
theorem Level.cost (h : Level V d q δ s) :
    Localized V d (q*s) (highPrice s) (allowance s) := by
  intro i
  have hd := h.pos
  have hs := h.scale
  have ha := amp_pos hs
  rw [← split_cost h.hd]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h.one i)
    (by unfold highPrice; positivity : 0 ≤ highPrice s)) ((h.many i).trans
      (size_le hd hs h.unit))).trans ?_
  unfold highPrice allowance
  linarith only [mul_le_mul_of_nonneg_right h.small (mul_pos hs ha).le,mul_pos hs ha]

omit [Fintype I] in
theorem Lines.letter (hd : Travel d) (q p : ℝ) :
    Localized (Reduction.letter (I:=I) (M:=M)) d q p p := by
  intro i
  rw [Reduction.letter,budgetF_single]
  simp [legCost,unitCost,hd.diag]

theorem Gate.rows (hg : Gate dt C U d s) : Rows (fun i j => U j i) d 2 := by
  intro i
  simp_rw [hg.symmetric i]
  exact (hg.row i).trans (by norm_num)

theorem Gate.op (hg : Gate dt C U d s) :
    ‖Matrix.of (weighted dt C)‖ ≤ 2^26/s := by
  have hs := hg.pos
  apply Mesh.from_rows (by positivity)
  intro i
  apply le_trans _ (hg.high i)
  exact sum_le_sum fun j _ => le_mul_of_one_le_right (abs_nonneg _)
    (le_add_of_nonneg_right (hg.travel.nn _ _))

end Reduction

end Kondo
