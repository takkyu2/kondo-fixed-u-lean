module

public import Kondo.ArrivalPlain

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype X] {σ : Spins π} {S R B : Finset V} {f F : Obs X} {α p : Gas.Tag}
  {W : List (Gas.Field X)} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop}

theorem SpinResponse.rough (H : SpinResponse π A O dt g b ξ) (σ : Spins π)
    (hr : 0 < r) (e : ℝ) : ∃ n : ℕ, Majorant A σ r e (n+1) := by
  choose c hc he using fun y w => (H.skew y (Pi.single w 1)).finite hr
  have hb (y : Bool) : 0 ≤ ∑ w, c y w := sum_nonneg fun w _ => hc y w
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ y, ∑ w, c y w)
  refine ⟨n,?_⟩
  intro y S f W hf _
  have eq : f = ∑ w, f w • (Pi.single w 1 : Obs X) := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  have hy : ∑ w, c y w ≤ (n:ℝ)+1 := (single_le_sum (f:=fun z => ∑ w, c z w)
    (fun z _ => hb z) (mem_univ y)).trans (by linarith)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ ((n:ℝ)+1)*r^W.length)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=S.card)))
  conv_lhs => rw [eq,map_sum,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((le_trans ?_
    (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ r^W.length))))
  rw [Finset.sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.norm w)).trans (he y w W)

variable [Fintype V]

theorem SpinResponse.bound (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (h₀ : AtBlank A σ (highPrice s) e) :
    Majorant A σ (highPrice s) e 1 := by
  obtain ⟨n,hn⟩ := H.rough σ (mul_pos (by norm_num) (amp_pos k.scale) :
    0 < highPrice s) e
  exact H.plain k h₀ n hn

end Reduction

end Kondo
