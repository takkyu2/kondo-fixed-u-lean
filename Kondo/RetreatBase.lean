module

public import Kondo.RetreatBudget

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

variable {I M L : Type} {F R D K U C H : I → I → ℝ}
  {B : L → L → ℝ} {T : I → L} {W : Weight I M} {X Y : List I}
  {m : List M} {P Q V : I → Poly I M} {A Z : Poly I M}
  {dt s t q δ g u a b : ℝ} {G : List M → List I → ℝ}

variable {p : ℝ} {k : Key I M}

theorem Safe.stop (hp : 0 ≤ p) (hb : 0 ≤ b) (h : 1 ≤ ratio q s)
    (hg : ∀ (m : List M) (X : List I), X.length % 2 = 0 →
      |G m X| ≤ b * 2^m.length * p^X.length) : Safe q s b p G := by
  refine ⟨hg,fun X hx => ?_⟩
  exact (hg [] X hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by simpa using h) hb) (pow_nonneg hp _))

theorem Safe.relax (h : Safe q s b p G) (hq : 0 < q) (hs : 0 < s)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hl : p ≤ a) : Safe q s b a G :=
  ⟨fun m X hx => (h.1 m X hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp hl _) (by positivity)),
    fun X hx => (h.2 X hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp hl _) (mul_nonneg hb (ratio_pos hq hs).le))⟩

theorem Safe.extra (h : Safe q (descend s) b (terminalPrice (descend s)) G)
    (hs : 0 < s) (hb : 0 ≤ b) (hu : 16 ≤ q*s)
    (hk : sector 0 k) (m : List M) :
    |insertions G id m [] k| ≤ b*2^m.length * unitCost (q*s) (lowPrice s) k := by
  simp only [insertions,List.map_id,List.append_nil,unitCost]
  have hh := h.1 (k.1++m) k.2 hk
  rw [List.length_append,pow_add,mul_comm _ ((2:ℝ)^m.length),← mul_assoc,mul_assoc _ (2^k.1.length)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) (by linarith) _) (pow_le_pow_left₀
      (term_pos (descend_pos hs)).le (term_next hs) _) (pow_nonneg (term_pos (descend_pos hs)).le _)
        (pow_nonneg (by linarith) _)) (by positivity))

end Chrono

end Reduction

end Kondo
