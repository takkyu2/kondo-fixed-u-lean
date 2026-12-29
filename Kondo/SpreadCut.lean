module

public import Kondo.SpreadLinear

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

open Noise

def privateNoise (I : Type) (K : J → J → ℝ) : I ⊕ J → I ⊕ J → ℝ
  | .inr i, .inr j => K i j
  | _, _ => 0

omit [Fintype I] in
theorem mix_prefix (v : I → L) (p : J → L) (K : J → J → ℝ)
    (X : List I) (Y : List J) (G : List L → ℝ) :
    Noise.mix (Sum.elim v p) (fun _ => 1) (privateNoise I K)
      (X.map Sum.inl ++ Y.map Sum.inr) G =
    Noise.mix id (fun _ => 1) K Y (fun u => G (X.map v ++ u.map p)) := by
  induction X generalizing G with
  | nil =>
    simp only [List.map_nil,List.nil_append]
    rw [mix_map (p := p) (a := fun _ => 1) (K := K)
      Sum.inr _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)]
    exact mix_pull ..
  | cons i X ih =>
    rw [List.map_cons,List.cons_append,Noise.mix_cons,Noise.no_cut (x := Sum.inl i) (K := privateNoise I K) _ (fun _ _ => rfl),
      one_mul,add_zero,ih]
    rfl

end Chrono

end Reduction

end Kondo
