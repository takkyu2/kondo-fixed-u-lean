module

public import Kondo.SpreadCut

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

variable {I J L : Type} [Fintype I] {G H : List I → ℝ} {C : I → I → ℝ}
  {W U : List (I → ℝ)} {x y : I → ℝ} {a b : ℝ} {R : J → I → ℝ} {M : List J}

def augment (C : I → I → ℝ) (R : J → I → ℝ) (K : J → J → ℝ) :=
  Noise.path (Sum.elim atom R) (fun _ => 1) (privateNoise I K) (bilinear C) 0

theorem pf_augment (hc : ∀ i j, C j i = -C i j) (R : J → I → ℝ) (K : J → J → ℝ)
    (X : List I) (Y : List J) :
    pf (augment C R K) (X.map Sum.inl ++ Y.map Sum.inr) =
      Noise.mix id (fun _ => 1) K Y (fun w =>
        spread (fun u => pf C (X++u)) (w.map R)) := by
  rw [augment,← pf_noise _ _ _ (bilinear_skew hc) (fun _ => zero_le_one),mix_prefix]
  simp_rw [spread_pf_prefix hc]

theorem augment_eq {P : I → I → ℝ} {D K : J → J → ℝ} {T : I → J}
    (hc : ∀ i j, C j i = -C i j)
    (h : ∀ i j, (∑ a, R j a * C i a) = ∑ a, P i a * D (T a) j)
    (hd : ∀ i j, K i j + bilinear C (R i) (R j) = D i j) :
    augment C R K = extend C P D T := by
  funext x y
  rcases x with i|i <;> rcases y with j|j <;>
    simp only [augment,Noise.path,Sum.elim_inl,Sum.elim_inr,privateNoise,
      zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,one_mul,zero_add,extend]
  · exact bilinear_atoms _ _ _
  · rw [bilinear_left,h]
  · rw [bilinear_skew hc,bilinear_left,h]
  exact hd i j

end Chrono

end Reduction

end Kondo
