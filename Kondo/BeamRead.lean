module

public import Kondo.BeamMask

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable {I : Type} {F : Fin n → Op V} {U : I → Fin n → Op V}

theorem back_line [Fintype I] (hl : L.Nodup) (hk : k ∈ L)
    (d : I → ℝ) (h : F k = ∑ i, d i • U i k)
    (he : ∀ i j, j ≠ k → U i j = F j) :
    backwards F L = ∑ i, d i • backwards (U i) L := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hl
    rw [backwards_cons]
    simp_rw [backwards_cons]
    rcases List.mem_cons.mp hk with rfl|hk
    · have hq (i : I) : backwards (U i) L = backwards F L := by
        apply congrArg List.prod
        exact List.map_congr_left fun j hm =>
          he i j (fun heq => hj (heq ▸ List.mem_reverse.mp hm))
      rw [h,Finset.mul_sum]
      simp only [hq,mul_smul_comm]
    have hq (i : I) : U i j = F j := he i j (by rintro rfl; contradiction)
    rw [ih hn hk,Finset.sum_mul]
    simp only [hq,smul_mul_assoc]

theorem Lab.linear_read (z : Lab V) [Fintype I]
    (d : I → ℝ) (h : F k = ∑ i, d i • U i k)
    (he : ∀ i j, j ≠ k → U i j = F j) :
    z.read F = ∑ i, d i * z.read (U i) := by
  have ht := back_line (F := fun j => z.trueStep (z.dt n) * F j)
    (U := fun i j => z.trueStep (z.dt n) * U i j)
    (List.nodup_finRange n) (List.mem_finRange k) d
    (by rw [h,Finset.mul_sum];simp only [mul_smul_comm]) (by intro i j hj;rw [he i j hj])
  unfold read runTime
  unfold trueStep at ht
  rw [ht,Finset.sum_mul,trace_sum,Finset.sum_div]
  simp only [smul_mul_assoc,trace_smul,smul_eq_mul,mul_div_assoc]

end Chrono

end Reduction

end Kondo
