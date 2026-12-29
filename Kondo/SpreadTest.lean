module

public import Kondo.SpreadPrice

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable (z : Lab V)

abbrev Strand (V : Type) (n : ℕ) := Gas.Field (Slot V n)
abbrev StrandMat (V : Type) (n : ℕ) := Strand V n → Strand V n → ℝ

def Lab.seed (n : ℕ) := Reduction.seed (ticks V n) (z.dt n) z.g z.u 0 (z.obs n)

theorem Lab.smooth_exact {P A K D : StrandMat V n}
    (h : ∀ i j, (∑ a, A j a * z.F n i a) = ∑ a, P i a * D a j)
    (hd : ∀ i j, K i j + bilinear (z.F n) (A i) (A j) = D i j) (l : Pick V n)
    (Y : List (Strand V n)) :
    unfoldWeight (z.seed n) (z.F n) P D id l Y =
      Noise.mix id (fun _ => 1) K Y (fun w => spread (z.value l) (w.map A)) := by
  rw [Lab.seed,unfolded,← augment_eq (T := id) (R := A) (K := K) (D := D) z.flip h hd]
  exact z.smooth l A K Y

theorem Lab.restore {P A K D : StrandMat V n} {a b : ℝ}
    (h : ∀ i j, (∑ v, A j v * z.F n i v) = ∑ v, P i v * D v j)
    (hd : ∀ i j, K i j + bilinear (z.F n) (A i) (A j) = D i j)
    (ha : 0 ≤ a) (hk : ∀ w, |pf K w| ≤ b^w.length)
    (l : Pick V n) (Y : List (Strand V n)) (hy : (-1:ℝ)^Y.length = 1)
    (hg : ∀ w : List (Strand V n), (-1:ℝ)^w.length = 1 → w.length ≤ Y.length →
      |spread (z.value l) (w.map A)| ≤ 2*z.mass*a^w.length) :
    |unfoldWeight (z.seed n) (z.F n) P D id l Y| ≤ 2*z.mass * (b+a)^Y.length := by
  rw [z.smooth_exact (A := A) (K := K) h hd]
  exact mix_even K Y ((spread_skew (z.alternating l)).map A) hy
    (mul_nonneg (by norm_num) z.mass_pos.le) ha hk hg

end Chrono

end Reduction

end Kondo
