module

public import Kondo.RetreatExact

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

variable {I M L : Type} [Fintype I] [Fintype M] {F R D K U C H : I → I → ℝ}
  {B : L → L → ℝ} {T : I → L} {W : Weight I M} {X Y : List I}
  {m : List M} {P Q V : I → Poly I M} {A Z : Poly I M}
  {dt s t q δ g u a b : ℝ} {G : List M → List I → ℝ}

def ratio (q s : ℝ) := 2^20/(q*s)

def Safe (q s b p : ℝ) (G : List M → List I → ℝ) : Prop :=
  (∀ (m : List M) (X : List I), X.length % 2 = 0 → |G m X| ≤ b * 2^m.length * p^X.length) ∧
  (∀ X : List I, X.length % 2 = 0 → |G [] X| ≤ b * ratio q s * p^X.length)

theorem ratio_pos (hq : 0 < q) (hs : 0 < s) : 0 < ratio q s := by
  unfold ratio;positivity

theorem term_pos (hs : 0 < s) : 0 < terminalPrice s :=
  mul_pos (by norm_num) (amp_pos hs)

theorem upper_ge (hs : 0 < s) : highPrice s ≤ terminalPrice s := by
  unfold highPrice terminalPrice
  linarith [amp_pos hs]

theorem ratio_step (hq : 0 < q) (hs : 0 < s) :
    ratio q (descend s) = 2^16 * ratio q s := by
  unfold ratio descend
  field_simp

theorem ratio_early (hq : 0 < q) (hs : 0 < s) (hu : s ≤ 1) :
    ratio q 1 ≤ ratio q s :=
  div_le_div_of_nonneg_left (by norm_num) (mul_pos hq hs)
    (mul_le_mul_of_nonneg_left hu hq.le)

theorem ratio_stop (hq : 0 < q) (hs : 0 < s) (hc : q*s ≤ 2^20) :
    1 ≤ ratio q s := (one_le_div (mul_pos hq hs)).mpr hc

end Chrono

end Reduction

end Kondo
