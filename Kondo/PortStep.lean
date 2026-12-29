module

public import Kondo.PortSlide
public import Kondo.PortCut
public import Kondo.PortRows

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}

variable [Fintype I] [Fintype M]

theorem Law.step (h : Law dt B T V G) (hd : Split B T A Z C U)
    (ho : ∀ i, InSector 1 (V i)) (m : List M) (Y : List D) :
    Step C U (joined dt C V) (window G T A Z m Y) := by
  refine ⟨h.window_skew,fun _ _ hx => h.window_finite hx,?_⟩
  intro k i
  funext X
  let W := k.2.map (A ∘ Z)
  let R := X.map T ++ Y.map A
  let a := (-1:ℝ)^k.2.length
  have ha : a*a = 1 := by
    rw [← sq,← sq_abs]
    simp [a,abs_pow]
  have ht := h.high_row hd i (k.1++m) (W++R)
  have hx : G (k.1++m) (T i::(W++R)) = a * window G T A Z m Y k (i::X) := by
    simpa only [List.cons_append,List.nil_append,List.length_map,window,List.map_cons,W,R,a] using
      (h.skew (k.1++m)).swap W [T i] R (by simp)
  have hu : (∑ j, U i j * G (k.1++m) (A (Z j)::(W++R))) =
      a * tailTest U (window G T A Z m Y) k i X := by
    simp only [tailTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    change _ = a * ((a * U i j) * G (k.1++m) (A (Z j)::(W++R)))
    rw [← mul_assoc,← mul_assoc,ha,one_mul]
  have hc : cut B (T i) (W++R) (G (k.1++m)) -
      ∑ j, U i j * cut B (A (Z j)) (W++R) (G (k.1++m)) =
      a * cut C i X (window G T A Z m Y k) := hd.contract i k.2 X Y _
  have hh := h.layer (InSector.joined ho dt C i) T A Z m Y k X
  rw [hx,hu,hc] at ht
  dsimp only [W,R] at ht
  rw [hh] at ht
  apply mul_left_cancel₀ (show a ≠ 0 by unfold a; exact pow_ne_zero _ (by norm_num))
  rw [remainder,Pi.add_apply,mul_add,mul_sub]
  unfold a at *
  linarith only [ht]

end Reduction

end Kondo
