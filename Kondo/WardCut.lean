module

public import Kondo.WardTally
public import Kondo.WardMatch

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M D : Type} {C U d : I → I → ℝ} {V J P Q R : I → Poly I M}
  {G : Input I M} {X Y : Poly I M} {q p dt a b : ℝ} {i j : I} {m : List M}
  {A B L : List I} {k u : Key I M}
variable {e f : Warp I M}

namespace Warp

theorem Fits.contract (he : e.Fits C U d V) (u : Key I M) (i : I) (A B : List I)
    (F : List I → ℝ) :
    cut C i A (fun X => e.tally u (B++X) * F (X.map e.fields)) =
      e.tally u (B++i::A) * cut C (e.fields i) (A.map e.fields) F := by
  induction A generalizing B F with
  | nil => simp
  | cons j A ih =>
    have hv := ih (B++[j]) (fun X => F (e.fields j::X))
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hv
    rw [cut_cons,List.map_cons,cut_cons,mul_sub,smul_eq_mul,smul_eq_mul]
    simp only [List.map_cons]
    rw [hv,tally_skip]
    congr 1
    rw [tally_two,he.cov]
    let z := e.parity * e.field i * e.field j
    have hz : z*z = 1 := by
      unfold z
      rw [mul_mul_mul_comm,mul_mul_mul_comm e.parity,square,field_square,field_square]
      norm_num
    unfold z at hz
    linear_combination -(e.tally u (B++A) * C i j * F (A.map e.fields)) * hz

theorem Fits.rem (he : e.Fits C U d V) (u : Key I M) (i : I) (A : List I) :
    remainder C (e.pull G u) i A = e.tally u (i::A) *
      remainder C (G (e.key u)) (e.fields i) (A.map e.fields) := by
  have hv := he.contract u i A [] (G (e.key u))
  simp only [List.nil_append] at hv
  rw [remainder,remainder,mul_sub]
  unfold pull
  rw [hv,List.map_cons]

theorem pull_skew (e : Warp I M) (h : ∀ u, Skew (G u)) (u : Key I M) :
    Skew (e.pull G u) := by
  intro A B L
  simp only [pull,List.map_append]
  rw [tally_swap,h _ _ _ _,List.length_map,List.length_map]
  ring

end Warp

end Reduction

end Kondo
