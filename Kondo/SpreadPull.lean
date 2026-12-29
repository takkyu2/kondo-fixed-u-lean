module

public import Kondo.SpreadMix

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

theorem mix_line {D : Type} (q : (D → ℝ) →ₗ[ℝ] ℝ)
    (K : J → J → ℝ) (W : List J) (F : List J → D → ℝ) :
    Noise.mix id (fun _ => 1) K W (fun u => q (F u)) =
      q (fun d => Noise.mix id (fun _ => 1) K W (fun u => F u d)) := by
  induction W using (measure (fun w : List J => w.length)).wf.induction generalizing F with
  | _ W ih =>
    cases W with
    | nil => simp
    | cons i W =>
      let A (v : List J) (d : D) :=
        Noise.mix id (fun _ => 1) K v (fun u => F u d)
      rw [Noise.mix_cons,one_mul,id_eq,ih W (Nat.lt_succ_self _) (fun u => F (i::u)),
        cut_congr (g := fun w => q (A w)) (fun w hw =>
          ih w (show w.length < (i::W).length by simp;omega) F),cut_line q K i W A,
        ← map_add]
      apply congrArg q
      funext d
      rw [Pi.add_apply,Noise.mix_cons,one_mul]
      rfl

end Chrono

end Reduction

end Kondo
